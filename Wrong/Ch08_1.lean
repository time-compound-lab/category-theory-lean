import Ken.Ch08

-- 『Lean 4ではじめる圏論入門』第8章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- わざと間違える
example (F : Shp ⥤ Type) :
    ofGr.obj (toGr.obj F) = F := rfl

end Ken
