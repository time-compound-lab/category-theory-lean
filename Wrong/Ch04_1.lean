import Ken.Ch04

-- 『Lean 4ではじめる圏論入門』第4章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- わざと間違える
example : (Nat × Bool) = (Bool × Nat) := rfl

end Ken
