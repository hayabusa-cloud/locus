# locus

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/locus.svg)](https://pkg.go.dev/code.hybscloud.com/locus)
[![Coverage](https://codecov.io/gh/hayabusa-cloud/locus/branch/main/graph/badge.svg)](https://codecov.io/gh/hayabusa-cloud/locus)
[![License](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Benchmarks](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml/badge.svg)](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

面向 Go 的无锁空间索引与区域事件库。

Locus 可以索引二维空间中的点、圆盘和矩形，也可以索引三维空间中的点、球体和长方体。即使其他 goroutine 正在更新空间，也可以用快照查询某个版本。订阅先列出开始时与区域相交的实体，随后报告每次进入（`Enter`）和离开（`Exit`）。坐标和半径使用有界整数。只要接触区域的边界就算相交。

## 安装

```sh
go get code.hybscloud.com/locus
```

需要 Go 1.27 或更高版本，以及 64 位 Linux。Locus 用 `iox` 提示何时继续读取或重试，用 `spin` 在多个写入操作竞争时调整重试间隔。调用方负责发起操作、管理时间、处理网络通信和应用自身的规则。

## 操作

要使用 `Watch`，请将 `Config.Subscriptions` 设为正整数。如果只需更新实体和查询快照，保留默认值 0 即可。

在[订阅示例](examples/watch/main.go)中，圆周上的一个点向外移动一个单位。移动前的快照和订阅的初始列表都包含这个点。`Read` 返回一个 `Exit` 事件，版本号对应这次移动。

```sh
GOWORK=off go run code.hybscloud.com/locus/examples/watch
```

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

等所有使用快照的查询都结束后再释放快照。每个游标和每个订阅都应由一个使用者管理，其他 goroutine 可以同时更新实体。`Batch.Through` 是该订阅已经完整读过的最新版本。如果要关闭订阅并读完待处理事件，先调用 `Close`，读完 `Initial`，再反复调用 `Read`，直到它返回 `nil`。需要丢弃未读事件时，调用 `Cancel`。关闭订阅本身不会产生 `Exit` 事件。

先处理 `dst[:batch.Count]`，再检查 `Read` 返回的错误。`iox.ErrMore` 表示还有内容需要检查，即使这次没有返回任何变化。`iox.ErrWouldBlock` 表示 `Read` 已经读到本次调用开始时看到的版本。这两个错误以及最终的 `nil` 都可能与变化一起返回。`Next` 和 `Initial` 完成时也返回 `nil`。可用容量不足时，写入操作可能返回 `iox.ErrWouldBlock`。调用方提供缓冲区，并决定何时重试。[API 约定](spec.md)

## 实现

Locus 按莫顿码排列实体，为每棵子树保存包围盒。写入方复制当前帧，在副本上修改，然后通过一次顺序一致的原子比较交换发布整帧。`New` 预先分配四个空间帧和句柄槽位，后续操作复用这些存储。复制一帧所需的时间与设定的实体容量和订阅容量成正比。复用帧之前，可能需要检查写入方、快照和订阅仍在使用哪些版本。一次查询可能遍历所有实体。[算法](formal/machine.md) · [时间和空间复杂度](formal/refine.md#resource-and-progress-bounds)

无锁保证针对整个系统。它要求有可用的存储和写入槽位，原子操作能够取得进展，调用方也遵守句柄的使用期限。单次调用可能一直重试。一个暂停读取的订阅就可能占满历史存储，此时更新可能返回 `iox.ErrWouldBlock`，不发布新版本。关闭操作复用当前帧。

## 测试

在 Locus 仓库的根目录运行 Go 检查。测试将几何判定和事件历史与独立实现对照，遍历一小组并发操作在模型中可能出现的执行顺序，运行数据竞态检测，并检查首次调用和重复调用时的内存分配。

```sh
bash verify.sh go
```

[基准测试指南](bench.md)介绍如何测量吞吐量和延迟。

## 许可证

[MIT](LICENSE)。©2026 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com)
