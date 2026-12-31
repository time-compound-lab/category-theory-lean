import Ken.Ch06

-- 『Lean 4ではじめる圏論入門』第6章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- わざと間違える
example : Shp.edge ⟶ Shp.vert :=
  ShpHom.src ≫ ShpHom.src

end Ken
