import Mathlib

-- 『Lean 4ではじめる圏論入門』第2章（本の原稿から書き出したもの）
open CategoryTheory

example {C : Type} [Category C] {W X Y Z : C}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ g ≫ h :=
  Category.assoc f g h

example : Category (SingleObj (Multiplicative ℕ)) :=
  inferInstance
