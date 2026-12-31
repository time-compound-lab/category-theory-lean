import Mathlib

-- 『Lean 4ではじめる圏論入門』第15章（本の原稿から書き出したもの）
open CategoryTheory Limits

variable {C D : Type} [Category C] [Category D]

example {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    PreservesLimits G :=
  adj.rightAdjoint_preservesLimits

-- その、いちばん小さな例
example (a b k : ℕ) (hk : 0 < k) :
    min a b / k = min (a / k) (b / k) := by
  apply eq_of_forall_le_iff
  intro t
  rw [Nat.le_div_iff_mul_le hk, le_min_iff,
    le_min_iff, Nat.le_div_iff_mul_le hk,
    Nat.le_div_iff_mul_le hk]
