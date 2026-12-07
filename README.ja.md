# locus

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/locus.svg)](https://pkg.go.dev/code.hybscloud.com/locus)
[![Coverage](https://codecov.io/gh/hayabusa-cloud/locus/branch/main/graph/badge.svg)](https://codecov.io/gh/hayabusa-cloud/locus)
[![License](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Benchmarks](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml/badge.svg)](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Go 向けのロックフリー空間索引と領域イベント。

Locus は、2 次元では点、円板、長方形を、3 次元では点、球体、直方体を索引に登録します。他の goroutine が空間を更新している間も、スナップショットを使えば特定のバージョンを検索できます。購読では、まず開始時に領域と交差していたエンティティを列挙し、その後の出入りを `Enter` と `Exit` で知らせます。座標と半径には範囲が限られた整数を使い、境界に触れた場合も交差に含めます。

## インストール

```sh
go get code.hybscloud.com/locus
```

64 ビット Linux と Go 1.27 以降が必要です。Locus は `iox` で読み続けるか再試行するかを伝え、複数の書き込みが競合したときは `spin` で再試行の間隔を調整します。操作の実行、時間の管理、通信、アプリケーション固有の判断は呼び出し側が担当します。

## 操作

`Watch` を使う場合は、`Config.Subscriptions` を 1 以上に設定します。エンティティの更新とスナップショットの検索だけなら、既定値の 0 で十分です。

[購読の例](examples/watch/main.go)では、円周上の点を外側に 1 単位移動します。移動前のスナップショットにも購読開始時の一覧にも、その点が含まれます。`Read` は、点が移動したバージョンの `Exit` を返します。

```sh
GOWORK=off go run code.hybscloud.com/locus/examples/watch
```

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

スナップショットは、それを使うすべての検索が終わるまで保持してください。各カーソルと各購読は 1 か所で管理します。他の goroutine は並行してエンティティを更新できます。`Batch.Through` は、その購読が最後まで読み終えた最新のバージョンです。未読のイベントを受け取ってから購読を終えるには、`Close` を呼び、`Initial` を最後まで読み、`Read` が `nil` を返すまで呼び続けます。未読分を破棄する場合は `Cancel` を呼びます。購読を閉じるだけでは `Exit` は発生しません。

`Read` のエラーを確認する前に `dst[:batch.Count]` を処理してください。`iox.ErrMore` は、今回は変更が 1 件も返らなくても、まだ調べる部分があることを示します。`iox.ErrWouldBlock` は、`Read` が呼び出しの開始時に見たバージョンまで追いついたことを示します。どちらのエラーでも、また最後に `nil` が返ったときも、変更が一緒に返ることがあります。`Next` と `Initial` も完了時に `nil` を返します。書き込みは空き容量が足りないと `iox.ErrWouldBlock` を返すことがあります。バッファーの用意と再試行の判断は呼び出し側が行います。[API 仕様](spec.md)

## 構成

Locus はエンティティをモートンキー順に並べ、各部分木に、その中の図形をすべて囲むボックスを保持します。書き込み側は現在のフレームをコピーして変更を加え、逐次一貫性のある 1 回の比較交換でフレーム全体を公開します。`New` が空間データを保存する4個のフレームとハンドル用のスロットをあらかじめ確保し、その後の操作はこの領域を使います。コピーにかかる時間は、エンティティと購読に設定した容量に比例します。フレームを再利用する前に、書き込み側、スナップショット、購読がどのバージョンを使っているか調べる場合があります。検索はすべてのエンティティを訪れることがあります。[アルゴリズム](formal/machine.md) · [時間と空間の計算量](formal/refine.md#resource-and-progress-bounds)

ロックフリーの進行保証はシステム全体に対するものです。必要な保存領域と書き込み用スロットに空きがあり、アトミック操作が進行し、呼び出し側がハンドルの有効期間を守ることを前提とします。個々の呼び出しは何度でも再試行する可能性があります。購読の読み取りが止まり、履歴の保存領域が埋まると、更新は何も公開せずに `iox.ErrWouldBlock` を返すことがあります。閉じるときは現在のフレームを再利用します。

## テスト

Go のテストは Locus リポジトリのルートで実行します。幾何判定とイベント履歴を独立した実装と照合し、少数の並行操作についてモデルで可能な実行順を調べます。さらにデータ競合を検査し、初回と反復時のメモリ割り当てを確認します。

```sh
bash verify.sh go
```

スループットとレイテンシーの測り方は[ベンチマークガイド](bench.md)にあります。

## ライセンス

[MIT](LICENSE)。©2026 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com)
