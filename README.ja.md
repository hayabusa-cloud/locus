# locus

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/locus.svg)](https://pkg.go.dev/code.hybscloud.com/locus)
[![Coverage](https://codecov.io/gh/hayabusa-cloud/locus/branch/main/graph/badge.svg)](https://codecov.io/gh/hayabusa-cloud/locus)
[![License](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Benchmarks](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml/badge.svg)](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Go 向けのロックフリー空間索引と領域イベント。

## 概要

locus パッケージは、2 次元または 3 次元の空間を検索し、指定した領域に出入りするエンティティを追跡する Go ライブラリです。各エンティティは ID と図形を持ちます。その図形と領域に共通の点が一つでもあれば、そのエンティティは領域のメンバーです。

スナップショットを使うと、他の goroutine が空間を更新している間も、同じバージョンに対して何度でも検索できます。ただし、次のスナップショットを取るまでに、ある更新でエンティティが領域に入り、次の更新で出ていくことがあります。

両方の変化を捉えるには、`Watch` で領域を購読します。開始時のバージョンの記録と変更の追跡開始は、一度のアトミックな操作で行われます。最初の一覧を読んでいる間に出入りがあっても、後から `Enter` や `Exit` を受け取れます。

## インストール

```sh
go get code.hybscloud.com/locus
```

locus パッケージを使うには、64 ビット Linux と Go 1.27 以降が必要です。`iox` で処理を続けるか再試行するかを伝え、複数の書き込みが競合したときは `spin` で再試行の間隔を調整します。操作の実行、時間の管理、通信、アプリケーション固有の判断は呼び出し側が担当します。

## 図形と領域

2 次元では点、円板、長方形を、3 次元では点、球体、直方体を使えます。座標と半径には同じ単位を選びます。コンストラクタに渡せる値は、座標が `-locus.Limit` から `locus.Limit` まで、半径が 0 から `locus.Limit` までの整数です。

円周上の点も円板に含まれます。二つの図形が交差するかどうかは `Intersects` で直接判定できます。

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

## 空間の操作

`locus.New` に次元数と各項目の容量を指定します。エンティティ、スナップショット、書き込み用のスロットはそれぞれ 1 以上必要です。`Config.Subscriptions` には同時に使う購読数を指定します。エンティティの更新とスナップショットの検索だけなら、既定値の 0 で十分です。

| API | 用途 |
|-----|------|
| `New`, `Config`, `Bytes` | 空間を作成し、容量と確保済みメモリを確認する |
| `Point`, `Point3`, `Circle`, `Sphere`, `Rect`, `Box` | 図形を作る |
| `Shape.Bounds` | 各軸の座標の最小値と最大値を取得する |
| `Insert`, `Replace`, `Remove` | エンティティを追加、更新、削除する |
| `Snapshot`, `Lookup`, `Query`, `Next`, `Release` | 特定のバージョンの空間を調べる |
| `Watch`, `Initial`, `Region`, `Read` | 開始時のメンバーを列挙し、領域を移動して変化を読む |
| 購読の `Close`, `Cancel` | 購読を閉じて残りのイベントを読むか、未読分を破棄する |
| 空間の `Close`, `Settled` | 空間を閉じ、ハンドルと書き込み用スロットが解放されたか確認する |

`Replace` で図形を変更しても ID は変わりません。`Remove` で削除した後に別のエンティティを追加すると、位置が同じでも新しい ID が割り当てられます。

### 点が円板の外に移動する例

[購読の例](examples/watch/main.go)では、`(10, 0)` に点を追加し、先ほどの円板を購読してからスナップショットを取ります。どちらの結果も読み出す前に、点を `(11, 0)` へ移動します。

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

`Initial` とスナップショットの検索はどちらもバージョン 3 を参照するため、移動前の点が見つかります。購読を閉じてから `Read` を呼んでも、バージョン 4 の `Exit` を受け取れます。バージョン 5 で購読を閉じても、新たな退出イベントは発生しません。

### 結果を分けて読み取る

`Next`、`Initial`、`Read` には空でないバッファーと、訪問回数の上限を表す正の整数を渡します。バッファーの長さで一度に受け取れる件数が決まり、訪問回数の上限で索引や履歴をどこまで調べられるかが決まります。訪問しても結果が得られないことがあります。

スナップショットの検索では、`Next` を呼ぶたびに `dst[:n]` を処理します。[領域内にエンティティがあるか調べる例](example_test.go)では、最初の呼び出しは木のルートだけを調べ、`(0, iox.ErrMore)` を返します。次の呼び出しでは 1 件見つかり、再び `iox.ErrMore` が返ります。存在を確認するだけなら、ここで検索を終えられます。スナップショットを使うすべての読み取りが終わったら `Release` を呼びます。

カーソルと購読はそれぞれ、同時に複数の呼び出し元が操作しないよう、所有者を一つに決めます。購読では、`Initial` が `nil` を返す最後の呼び出しまで毎回 `dst[:n]` を受け取ってから、`Read` に進みます。`Read` のエラーを確認する前に `dst[:batch.Count]` を処理してください。以下のどの戻り値でも変更が一緒に返ることがあります。

| 戻り値 | 次の操作 |
|---|---|
| `iox.ErrMore` | 今回の結果が 0 件でも、同じ操作を続けます。 |
| `iox.ErrWouldBlock` | `Read` が呼び出しの開始時に確認したバージョンまで追いつきました。更新があったら再び読み取ります。 |
| `nil` | `Next` または `Initial` は完了です。`Read` の場合は購読の終了バージョン `Batch.Closed` に達し、スロットが解放されています。 |

### 一つのバージョンを 2 回に分けて読む

購読が通知するのはメンバーの変化です。点が領域内で移動してもイベントは発生しません。一方、`Region` を 1 回呼ぶだけで複数の点が同時に領域に入ることがあります。

[二つの点の例](example_test.go)では、バージョン 5 で領域を広げると両方の点が入ります。バッファーには一度に 1 件しか入りません。

| `Read` の呼び出し | イベント | `Change.Version` | `Batch.Through` | 戻り値 |
|---|---|---|---|---|
| 1 | `Enter` | 5 | 4 | `iox.ErrMore` |
| 2 | `Enter` | 5 | 5 | `iox.ErrWouldBlock` |

`Batch.Through` は購読で最後まで確認した最新のバージョンです。二つの点は同時に入ったので、`Through` が 5 に達してから新しいメンバー一覧を公開します。イベントのないバージョンでも `Through` は進みます。

未読のイベントを受け取るには、`Close` を呼び、`Initial` を最後まで読み、`Read` が `nil` を返すまで呼び続けます。最後の読み取りで `Batch.Through` が示すのは `Batch.Closed` の一つ前のバージョンです。未読分を破棄する場合は `Cancel` を呼びます。[API 仕様](spec.md)

## 記憶領域と進行保証

`New` は空間索引全体を格納できるフレームを 4 個確保し、設定に応じてハンドル用のスロットも確保します。その後の操作はこの領域を再利用します。locus パッケージは各図形の中心座標からモートンキーを求め、その順に図形を並べます。各部分木に境界ボックスがあるため、検索時に枝全体を飛ばせます。最悪の場合はすべてのエンティティを調べます。

索引を更新するときは、書き込み側が現在のフレームをコピーして変更を加え、逐次一貫性のある 1 回の比較交換で新しいフレームを公開します。コピーにかかる時間は、エンティティと購読に設定した容量に比例します。フレームを再利用する前に、書き込み側、スナップショット、購読がどのフレームを使っているか調べる場合があります。[アルゴリズム](formal/machine.md) · [時間と空間の計算量](formal/refine.md#resource-and-progress-bounds)

更新とスナップショット取得に対するロックフリーの進行保証は、システム全体に適用されます。必要な記憶領域と書き込み用スロットに空きがあり、アトミック操作が進行し、呼び出し側がハンドルの有効期間を守ることが前提です。個々の呼び出しでは再試行が続くことがあります。

購読の読み取りが止まると、履歴が残って次の更新に必要な空きがなくなることがあります。書き込みが `iox.ErrWouldBlock` を返した場合、新しいバージョンは公開されていません。購読を読み進めたりスナップショットを解放したりすると、フレームが空くことがあります。書き込み用スロットに空きがあれば、現在のフレームを使って空間や購読を閉じられます。

## テスト

Go のテストは locus リポジトリのルートで実行します。幾何判定とイベント履歴を独立した実装と照合し、少数の並行操作についてモデルで可能な実行順を調べます。さらにデータ競合を検査し、初回と反復時のメモリ割り当てを確認します。

```sh
bash verify.sh go
```

スループットとレイテンシーの測り方は[ベンチマークガイド](bench.md)にあります。

## ライセンス

[MIT](LICENSE)。©2026 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com)
