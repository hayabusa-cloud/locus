# locus

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/locus.svg)](https://pkg.go.dev/code.hybscloud.com/locus)
[![Coverage](https://codecov.io/gh/hayabusa-cloud/locus/branch/main/graph/badge.svg)](https://codecov.io/gh/hayabusa-cloud/locus)
[![License](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Benchmarks](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml/badge.svg)](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

面向 Go 的无锁空间索引与区域事件库。

## 概述

locus 包是一个 Go 空间索引库，用于查询二维或三维空间中的实体，并跟踪哪些实体进入或离开指定区域。每个实体都有一个 ID 和一个形状。只要实体的形状与区域有一个公共点，就算区域内的成员。

使用快照时，即使其他 goroutine 正在更新空间，多次查询也可以基于同一个版本。两次快照之间，实体可能在一次更新中进入区域，又在下一次更新中离开。

要捕捉这两次变化，可以用 `Watch` 订阅该区域。记录起始版本和开始跟踪变化是同一个原子操作。即使实体在你读取初始列表时进出区域，之后仍能读到相应的 `Enter` 或 `Exit` 事件。

## 安装

```sh
go get code.hybscloud.com/locus
```

使用 locus 包需要 Go 1.27 或更高版本和 64 位 Linux。该包用 `iox` 表示何时继续或重试，多个写入方竞争时用 `spin` 调整重试间隔。应用程序负责发起操作、管理时间、处理网络通信和业务规则。

## 形状与区域

二维空间支持点、圆盘和矩形，三维空间支持点、球体和长方体。坐标和半径使用同一计量单位。构造函数接受的坐标是 `-locus.Limit` 到 `locus.Limit` 之间的整数，半径是 0 到 `locus.Limit` 之间的整数。

圆周上的点也算与圆盘相交。可以直接用 `Intersects` 判断两个形状是否相交。

```go
disk, err := locus.Circle(0, 0, 10)
if err != nil {
	panic(err)
}
for _, x := range []int32{10, 11} {
	p, err := locus.Point(x, 0)
	if err != nil {
		panic(err)
	}
	fmt.Println(x, disk.Intersects(p))
}
// 10 true
// 11 false
```

## 空间操作

调用 `locus.New` 时指定维数和各项容量。实体、快照和写入操作的容量都至少为 1。将 `Config.Subscriptions` 设为需要同时使用的订阅数。如果只需更新实体和查询快照，保留默认值 0 即可。

| API | 用途 |
|------|------|
| `New`, `Config`, `Bytes` | 创建空间，查看容量和预留内存 |
| `Point`, `Point3`, `Circle`, `Sphere`, `Rect`, `Box` | 构造形状 |
| `Shape.Bounds` | 获取每个轴上的最小和最大坐标值 |
| `Insert`, `Replace`, `Remove` | 添加、更新或删除一个实体 |
| `Snapshot`, `Lookup`, `Query`, `Next`, `Release` | 查询指定版本的空间 |
| `Watch`, `Initial`, `Region`, `Read` | 列出初始成员、移动区域、读取变化 |
| 订阅的 `Close`, `Cancel` | 关闭订阅并读完剩余事件，或丢弃未读事件 |
| 空间的 `Close`, `Settled` | 关闭空间，检查句柄和写入槽位是否已释放 |

`Replace` 保留实体的 ID。用 `Remove` 删除实体后，即使在同一位置插入另一个实体，新实体也会获得不同的 ID。

### 一个点移出圆盘

[订阅示例](examples/watch/main.go)先在 `(10, 0)` 插入一个点，订阅上面的圆盘并获取快照。在读取订阅和快照之前，示例就把点移到了 `(11, 0)`。

```sh
GOWORK=off go run code.hybscloud.com/locus/examples/watch
```

```text
moved outside at version 4
initial members at version 3: 1
snapshot matches at version 3: 1
Exit at version 4
closed at version 5, read through 4
settled: true
```

`Initial` 和快照查询读到的都是版本 3，因此都能找到这个点。即使先关闭订阅再调用 `Read`，也能收到版本 4 的 `Exit` 事件。版本 5 的关闭操作不会产生额外的离开事件。

### 分批读取

调用 `Next`、`Initial` 和 `Read` 时，请提供非空缓冲区，并用正整数指定访问次数上限。缓冲区决定一次能装下多少条结果，访问次数上限决定一次能检查多少索引节点或历史记录。一次访问可能没有结果。

查询快照时，每次调用 `Next` 后先处理 `dst[:n]`。在[判断区域是否有实体的示例](example_test.go)中，第一次调用只访问了索引树的根节点，返回 `(0, iox.ErrMore)`。第二次调用找到了匹配项，同时仍返回 `iox.ErrMore`。如果只关心区域内有没有实体，找到一个就可以停止搜索。等最后一个使用快照的读取操作结束后，再调用 `Release`。

每个游标和每个订阅都由一个使用者管理。先逐次收集 `Initial` 返回的 `dst[:n]`，直到它返回 `nil`，再调用 `Read`。每次都先处理 `dst[:batch.Count]`，再检查 `Read` 返回的错误。以下三种返回值都可能伴随事件。

| 返回值 | 下一步 |
|---|---|
| `iox.ErrMore` | 继续上一次操作，即使本次没有返回任何结果。 |
| `iox.ErrWouldBlock` | `Read` 已经读到本次调用开始时看到的版本。等下一次更新后再读。 |
| `nil` | `Next` 或 `Initial` 已完成。对 `Read` 而言，订阅已读到关闭版本 `Batch.Closed` 并释放了槽位。 |

### 分两次读完同一个版本

订阅只报告成员变化。一个点在区域内部移动不会产生事件，而调用一次 `Region` 就可能让多个点同时进入区域。

在[两个点的示例](example_test.go)中，区域在版本 5 扩大，两个点同时进入。调用方提供的缓冲区每次只能容纳一个事件。

| `Read` 调用次数 | 事件 | `Change.Version` | `Batch.Through` | 返回值 |
|---|---|---|---|---|
| 1 | `Enter` | 5 | 4 | `iox.ErrMore` |
| 2 | `Enter` | 5 | 5 | `iox.ErrWouldBlock` |

`Batch.Through` 表示订阅已检查完的最新版本。两个点是同时进入的，所以要等 `Through` 达到 5 才能对外报告这个版本的成员列表。即使某个版本没有事件，`Through` 也能向前推进。

要保留待处理的事件，先调用 `Close`，读完 `Initial`，再反复调用 `Read`，直到它返回 `nil`。最后一次读取时，`Batch.Through` 是 `Batch.Closed` 的前一个版本。要丢弃未读的事件，调用 `Cancel`。[API 约定](spec.md)

## 存储与进展保证

`New` 预先分配四个帧，每个帧都能容纳一份完整的空间索引。它还会按配置预留句柄槽位。后续操作复用这些存储。locus 包按形状中心的莫顿码排序。每棵子树都有一个包围盒，查询时可以跳过整个分支。最坏情况下，一次查询会访问所有实体。

更新空间时，写入方复制当前帧，在副本上修改，再用一次具有顺序一致性的原子比较交换发布新帧。复制时间与配置的实体容量和订阅容量成正比。复用帧之前，可能需要检查写入方、快照和订阅仍在使用哪些帧。[算法](formal/machine.md) · [时间和空间复杂度](formal/refine.md#resource-and-progress-bounds)

更新和获取快照的无锁进展保证适用于整个系统。它要求有可用的存储和写入槽位，原子操作能够取得进展，调用方也遵守句柄的使用期限。单次调用可能一直重试。

暂停读取的订阅可能占用过多历史存储，导致后续更新无法进行。写入操作返回 `iox.ErrWouldBlock` 时，没有发布新版本。继续读取订阅或释放快照都可能腾出帧。只要还有写入槽位，就能复用当前帧来关闭空间或订阅。

## 测试

在 locus 仓库的根目录运行 Go 检查。测试将几何判定和事件历史与独立实现对照，遍历一小组并发操作在模型中可能出现的执行顺序，运行数据竞态检测，并检查首次调用和重复调用时的内存分配。

```sh
bash verify.sh go
```

[基准测试指南](bench.md)介绍如何测量吞吐量和延迟。

## 许可证

[MIT](LICENSE)。©2026 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com)
