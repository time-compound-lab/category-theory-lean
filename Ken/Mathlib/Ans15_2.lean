import Mathlib
open CategoryTheory

-- 練習 15.2 の答え
example {C D : Type} [Category C] [Category D]
    {F G : C ⥤ D} (i : F ≅ G) (X : C) :
    F.obj X ≅ G.obj X := by
  exact i.app X
