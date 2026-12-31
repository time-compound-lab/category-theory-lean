import Mathlib

-- 『Lean 4ではじめる圏論入門』第15章（本の原稿から書き出したもの）
open CategoryTheory

variable {C D : Type} [Category C] [Category D]

-- 第4章の Iso.trans と、第5章の mapIso の証明
example {X Y Z : C} (i : X ≅ Y) (j : Y ≅ Z) :
    (i.hom ≫ j.hom) ≫ j.inv ≫ i.inv = 𝟙 X := by
  simp

example (F : C ⥤ D) {X Y : C} (i : X ≅ Y) :
    F.map i.hom ≫ F.map i.inv = 𝟙 (F.obj X) := by
  rw [← F.map_comp, i.hom_inv_id, F.map_id]

-- 自然性を使って、図の中を動かす
example {F G : C ⥤ D} (α : F ⟶ G) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map f ≫ F.map g ≫ α.app Z
      = α.app X ≫ G.map f ≫ G.map g := by
  simp
