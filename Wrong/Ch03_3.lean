import Ken.Ch03

-- 『Lean 4ではじめる圏論入門』第3章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- わざと間違える
instance : Category Nat where
  Hom a b := a ≤ b
  id a := Nat.le_refl a
  comp f g := Nat.le_trans f g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end Ken
