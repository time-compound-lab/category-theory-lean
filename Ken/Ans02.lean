import Ken.Ch02

-- 『Lean 4ではじめる圏論入門』第2章の練習の解答（本の原稿から書き出したもの）
namespace Ch02
open Category (id_comp comp_id assoc)

namespace Ans1
-- 練習 2.1 の答え
inductive Pt2
  | star

instance : Category Pt2 where
  Hom _ _ := Nat
  id _ := 0
  comp m n := max m n
  id_comp f := by exact Nat.zero_max f
  comp_id f := by exact Nat.max_zero f
  assoc f g h := by exact Nat.max_assoc f g h
end Ans1

namespace Ans2
-- 練習 2.2 の答え
theorem sub_not_assoc :
    ¬ ∀ a b c : Nat, (a - b) - c = a - (b - c) := by
  intro h
  exact absurd (h 1 1 1) (by decide)
end Ans2

namespace Ans3
-- 練習 2.3 の答え
example {C : Type} [Category C] {A B X Y Z : C}
    (f : A ⟶ B) (g : B ⟶ X) (h : X ⟶ Y)
    (k : Y ⟶ Z) :
    ((f ≫ g) ≫ h) ≫ k = f ≫ (g ≫ (h ≫ k)) := by
  rw [assoc, assoc]
end Ans3

end Ch02
