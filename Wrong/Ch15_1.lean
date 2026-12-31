import Mathlib
open CategoryTheory

-- わざと間違える
example : Category Bool where
  Hom _ _ := ℕ
  id _ := 1
  comp f g := f + g
  assoc _ _ _ := add_assoc _ _ _
