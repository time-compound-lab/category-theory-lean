import Mathlib

-- 練習 15.3 の答え
example (a b k : ℕ) (hk : 0 < k) :
    max a b * k = max (a * k) (b * k) := by
  apply eq_of_forall_ge_iff
  intro t
  rw [← Nat.le_div_iff_mul_le hk, max_le_iff,
    max_le_iff, Nat.le_div_iff_mul_le hk,
    Nat.le_div_iff_mul_le hk]
