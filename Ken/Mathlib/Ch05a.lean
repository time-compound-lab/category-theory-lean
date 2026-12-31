import Mathlib

-- 『Lean 4ではじめる圏論入門』第5章（本の原稿から書き出したもの）
open CategoryTheory

variable {C D E : Type} [Category C] [Category D]
  [Category E]

example (F : C ⥤ D) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (f ≫ g) = F.map f ≫ F.map g :=
  F.map_comp f g

example (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E := F ⋙ G

example : C ⥤ C := 𝟭 C

example (F : C ⥤ D) {X Y : C} (i : X ≅ Y) :
    F.obj X ≅ F.obj Y := F.mapIso i

-- 順序を保つ関数から、関手を作る
example : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun n => n / 3)
    fun _ _ h => Nat.div_le_div_right h
