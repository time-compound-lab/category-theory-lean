import Ken.Ch14

-- 『Lean 4ではじめる圏論入門』第14章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)
variable {C : Type u} [Category.{v} C]
variable {X : C} {F : C ⥤ Type v}

namespace Ans1
-- 練習 14.1 の答え
def homOfIso {X Y : C} (i : X ≅ Y) :
    homF X ≅ homF Y where
  hom := pre i.inv
  inv := pre i.hom
  hom_inv := by
    apply NatTrans.ext
    intro Z
    funext f
    show i.hom ≫ i.inv ≫ f = f
    rw [← assoc, i.hom_inv, id_comp]
  inv_hom := by
    apply NatTrans.ext
    intro Z
    funext f
    show i.inv ≫ i.hom ≫ f = f
    rw [← assoc, i.inv_hom, id_comp]
end Ans1

namespace Ans2
-- 練習 14.2 の答え
example (a b c : Nat) :
    min (min a b) c = min a (min b c) := by
  apply le_yoneda
  intro t
  rw [Nat.le_min, Nat.le_min, Nat.le_min,
    Nat.le_min, and_assoc]
end Ans2

namespace Ans3
-- 練習 14.3 の答え
example (n a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    n / a / b = n / (a * b) := by
  apply le_yoneda
  intro t
  rw [Nat.le_div_iff_mul_le hb,
    Nat.le_div_iff_mul_le ha,
    Nat.le_div_iff_mul_le (Nat.mul_pos ha hb),
    Nat.mul_assoc, Nat.mul_comm b a]
end Ans3

end Ken
