import Ken.Ch07

-- 『Lean 4ではじめる圏論入門』第7章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- わざと間違える
example : NatTrans (listF : Type ⥤ Type) listF where
  app X := fun _ => [0]
  naturality f := rfl

end Ken
