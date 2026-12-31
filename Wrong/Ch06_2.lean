import Ken.Ch06

-- 『Lean 4ではじめる圏論入門』第6章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- わざと間違える
def home' : Fin 3 → Fin 2 := [0, 1, 1].get

def moved : Tab ⥤ Type :=
  tables who home' dest (by decide)

end Ken
