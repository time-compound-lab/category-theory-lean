import Mathlib

-- 『Lean 4ではじめる圏論入門』第7章（本の原稿から書き出したもの）
open CategoryTheory

variable {C D : Type} [Category C] [Category D]
  {F G : C ⥤ D}

example (α : F ⟶ G) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ α.app Y = α.app X ≫ G.map f :=
  α.naturality f

example (α β : F ⟶ G) (h : ∀ X, α.app X = β.app X) :
    α = β := by
  ext X
  exact h X
