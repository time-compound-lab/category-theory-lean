# 『Lean 4ではじめる圏論入門』のコード

圏・関手・自然変換から米田の補題まで　手を動かして確かめる現代数学

Time & Compound Lab の本『Lean 4ではじめる圏論入門』（アベル・ファクルデ）に載っているコードの全部です。

## 手に入れ方

- 緑の「Code」ボタン →「Download ZIP」で、まとめて手に入ります。
- git を使うなら：`git clone https://github.com/time-compound-lab/category-theory-lean.git`

## 動かし方

必要なもの：Lean 4（elan で入れる。版は lean-toolchain のとおり 4.34.1）と Mathlib v4.34.1（下の lake exe cache get で取ってくる）

例：

```
lake exe cache get
lake build
```

## フォルダ

`Ken/Ch03.lean` は第3章のように、章ごとに 1 つのファイルです。第3章から第14章までは、前の章のファイルを読み込んで続きます。`Ken/Ans03.lean` は第3章の練習の解答、`Ken/Mathlib/` は Mathlib を使う枠（一枠一ファイル）、`Wrong/` は本でわざと間違えた枠です（`lake build` では検査しません。開くとエラーが出るのが正しい動きです）。ブラウザで試すときは、本の枠を順に貼ってください。

## 使ってよい範囲

MIT ライセンスです。自由に写し、直し、使ってください。
