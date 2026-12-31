import Ken.Ch07

-- 『Lean 4ではじめる圏論入門』第7章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Ans1
-- 練習 7.1 の答え
def twice :
    NatTrans (listF : Type ⥤ Type) listF where
  app X := fun l => List.append l l
  naturality f := by
    funext l
    exact List.map_append.symm
end Ans1

namespace Ans2
-- 練習 7.2 の答え
def twoThree : NatTrans (mulF 2) (mulF 3) :=
  leNat _ _ fun n =>
    ⟨Nat.mul_le_mul_left n (by decide)⟩
end Ans2

end Ken
