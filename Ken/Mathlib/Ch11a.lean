import Mathlib

-- 『Lean 4ではじめる圏論入門』第11章（本の原稿から書き出したもの）
open CategoryTheory

variable {C D : Type} [Category C] [Category D]
  {F : C ⥤ D} {G : D ⥤ C}

example (adj : F ⊣ G) : 𝟭 C ⟶ F ⋙ G := adj.unit
example (adj : F ⊣ G) : G ⋙ F ⟶ 𝟭 D := adj.counit

example (adj : F ⊣ G) (X : C) :
    F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X)
      = 𝟙 (F.obj X) :=
  adj.left_triangle_components X

example (adj : F ⊣ G) : CategoryTheory.Monad C :=
  adj.toMonad
