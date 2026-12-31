import Mathlib
open CategoryTheory

-- わざと間違える
example {C : Type} [Category.{0} C] (X : C)
    (F : Cᵒᵖ ⥤ Type 1) := yoneda.obj X ⟶ F
