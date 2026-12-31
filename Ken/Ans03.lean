import Ken.Ch03

-- 『Lean 4ではじめる圏論入門』第3章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Ans2
-- 練習 3.2 の答え
def toZero (a : DvdCat) :
    a ⟶ ((0 : Nat) : DvdCat) := by
  exact ⟨Nat.dvd_zero a⟩
end Ans2

namespace Ans3
-- 練習 3.3 の答え
example (A B C : Type)
    (f : Op.op C ⟶ Op.op B) (g : Op.op B ⟶ Op.op A)
    (x : A) : (f ≫ g) x = f (g x) := by
  rfl
end Ans3

end Ken
