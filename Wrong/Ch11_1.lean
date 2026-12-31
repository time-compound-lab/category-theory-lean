import Ken.Ch11

-- 『Lean 4ではじめる圏論入門』第11章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- わざと間違える
def badJoin (l : List (List Nat)) : List Nat :=
  l.flatten.reverse

example :
    badJoin ([1, 2].map fun x => [x]) = [1, 2] := by
  decide

end Ken
