import Mathlib

-- 『Lean 4ではじめる圏論入門』第8章（本の原稿から書き出したもの）
open CategoryTheory

variable {C D E : Type} [Category C] [Category D]
  [Category E]

example : Category (C ⥤ D) := inferInstance

example {F G : C ⥤ D}
    (i : (X : C) → F.obj X ≅ G.obj X)
    (h : ∀ {X Y : C} (f : X ⟶ Y),
      F.map f ≫ (i Y).hom = (i X).hom ≫ G.map f) :
    F ≅ G :=
  NatIso.ofComponents i h

example {F G : C ⥤ D} (α : F ⟶ G) (H : D ⥤ E) :
    F ⋙ H ⟶ G ⋙ H := Functor.whiskerRight α H

example (e : C ≌ D) : C ⥤ D := e.functor
