import Ken.Ch12

-- 『Lean 4ではじめる圏論入門』第12章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- わざと間違える
example {C : Type u} [Category.{v} C] {X Y Z : C}
    (g : Y ⟶ Z) (f : Y ⟶ X) : Z ⟶ X :=
  g ≫ f

end Ken
