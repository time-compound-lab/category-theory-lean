import Mathlib

-- 『Lean 4ではじめる圏論入門』第1章（本の原稿から書き出したもの）
open CategoryTheory

def twice (n : ℕ) : ℕ := 2 * n
def next (n : ℕ) : ℕ := n + 1

-- ↾f は「関数 f を、圏の矢印とみなしたもの」
example : (↾twice ≫ ↾next) 3 = next (twice 3) := rfl

example (A B : Type) (f : A ⟶ B) : 𝟙 A ≫ f = f :=
  Category.id_comp f
