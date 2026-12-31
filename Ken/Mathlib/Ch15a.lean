import Mathlib

-- 『Lean 4ではじめる圏論入門』第15章（本の原稿から書き出したもの）
open CategoryTheory

example {C : Type} [Category C] {X Y Z : C}
    (i : X ≅ Y) (f : X ⟶ Z) :
    i.hom ≫ i.inv ≫ f = f := by
  exact?
