import Mathlib

-- 『Lean 4ではじめる圏論入門』第6章（本の原稿から書き出したもの）
open CategoryTheory Limits

-- 二本の関数から、設計図の圏からの関手を作る
example (V E : Type) (s t : E → V) :
    WalkingParallelPair ⥤ Type :=
  parallelPair (↾s) (↾t)

example (V E : Type) (s t : E → V) :
    (parallelPair (↾s) (↾t)).map
      WalkingParallelPairHom.left = ↾s := rfl
