import Mathlib

-- 『Lean 4ではじめる圏論入門』第15章（本の原稿から書き出したもの）
open CategoryTheory

-- 「2 倍する」関手。法則は書いていない
def dbl : ℕ ⥤ ℕ where
  obj n := 2 * n
  map f :=
    homOfLE (Nat.mul_le_mul_left 2 (leOfHom f))

-- 直線の上の点。矢印は「どれだけ動くか」
structure Pnt where
  x : ℤ

instance : Category Pnt where
  Hom a b := { d : ℤ // a.x + d = b.x }
  id a := ⟨0, by simp⟩
  comp f g :=
    ⟨f.1 + g.1, by rw [← add_assoc, f.2, g.2]⟩
  assoc f g h := Subtype.ext (add_assoc _ _ _)
