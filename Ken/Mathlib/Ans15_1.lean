import Mathlib
open CategoryTheory

-- 練習 15.1 の答え
example {C D E : Type} [Category C] [Category D]
    [Category E] {F : C ⥤ D} {G : D ⥤ C}
    {F' : D ⥤ E} {G' : E ⥤ D}
    (a : F ⊣ G) (b : F' ⊣ G') :
    F ⋙ F' ⊣ G' ⋙ G := by
  exact a.comp b
