import Ken.Ch11

-- 『Lean 4ではじめる圏論入門』第11章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Ans3
-- 練習 11.3 の答え
theorem div_mul_div (k : Nat) (hk : 0 < k)
    (y : LeCat) :
    Nat.div (Nat.mul (Nat.div y k) k) k
      = Nat.div y k := by
  apply Nat.le_antisymm
  · exact ((divF k).map
      ((mulDiv k hk).counit.app y)).down
  · exact ((mulDiv k hk).unit.app
      ((divF k).obj y)).down
end Ans3

end Ken
