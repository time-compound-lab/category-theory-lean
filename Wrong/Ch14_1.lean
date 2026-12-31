import Ken.Ch14

-- 『Lean 4ではじめる圏論入門』第14章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)
variable {C : Type u} [Category.{v} C]
variable {X : C} {F : C ⥤ Type v}

-- わざと間違える
example {X Y : C} (i : homF X ≅ homF Y) : X ⟶ Y :=
  toElem i.hom

end Ken
