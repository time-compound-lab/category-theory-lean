import Ken.Ch05

-- 『Lean 4ではじめる圏論入門』第5章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- わざと間違える
def fakeF : Type ⥤ Type where
  obj X := List X
  map f := fun l => (l.map f).reverse
  map_id X := rfl
  map_comp f g := rfl

end Ken
