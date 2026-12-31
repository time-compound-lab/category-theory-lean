import Ken.Ch13

-- 『Lean 4ではじめる圏論入門』第13章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)
variable {C : Type u} [Category.{v} C]
variable {X : C} {F : C ⥤ Type v}

-- わざと間違える
def bad {Y : C} (α : homF X ⟶ F) : F.obj Y :=
  α.app Y (𝟙 X)

end Ken
