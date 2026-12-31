import Mathlib

-- 『Lean 4ではじめる圏論入門』第15章（本の原稿から書き出したもの）
open CategoryTheory Opposite

universe v u
variable {A : Type u} [Category.{v} A]
  {X X' : Aᵒᵖ ⥤ Type v} {a a' : A}

-- 前層 X を取り替える
example (α : yoneda.obj a ⟶ X) (θ : X ⟶ X') :
    yonedaEquiv (α ≫ θ)
      = θ.app (op a) (yonedaEquiv α) :=
  yonedaEquiv_comp α θ

-- 対象 a を取り替える
example (α : yoneda.obj a ⟶ X) (f : a' ⟶ a) :
    yonedaEquiv (yoneda.map f ≫ α)
      = X.map f.op (yonedaEquiv α) :=
  (yonedaEquiv_naturality α f).symm
