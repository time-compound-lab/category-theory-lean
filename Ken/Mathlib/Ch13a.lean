import Mathlib

-- 『Lean 4ではじめる圏論入門』第13章（本の原稿から書き出したもの）
open CategoryTheory

universe v u
variable {C : Type u} [Category.{v} C]

-- 私たちの形：Hom(X, -) からの自然変換
example (X : C) (F : C ⥤ Type v) :
    (coyoneda.obj (Opposite.op X) ⟶ F) ≃ F.obj X :=
  coyonedaEquiv

-- 教科書の形：Hom(-, X) からの自然変換
example (X : C) (P : Cᵒᵖ ⥤ Type v) :
    (yoneda.obj X ⟶ P) ≃ P.obj (Opposite.op X) :=
  yonedaEquiv

-- 中身も同じ：恒等射の行き先を読む
example (X : C) (P : Cᵒᵖ ⥤ Type v)
    (α : yoneda.obj X ⟶ P) :
    yonedaEquiv α =
      α.app (Opposite.op X) (𝟙 X) := rfl
