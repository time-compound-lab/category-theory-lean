import Mathlib

-- 『Lean 4ではじめる圏論入門』第12章（本の原稿から書き出したもの）
open CategoryTheory

variable {C : Type} [Category C]

example (X Y : C) :
    (coyoneda.obj (Opposite.op X)).obj Y = (X ⟶ Y) :=
  rfl

example (X Y : C) :
    (yoneda.obj X).obj (Opposite.op Y) = (Y ⟶ X) :=
  rfl

example (F : C ⥤ Type) : Prop := F.IsCorepresentable
