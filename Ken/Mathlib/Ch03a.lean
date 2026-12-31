import Mathlib

-- 『Lean 4ではじめる圏論入門』第3章（本の原稿から書き出したもの）
open CategoryTheory

universe u

example : Category.{u, u + 1} (Type u) :=
  inferInstance

-- 関数を、型の圏の射とみなす
example (f : ℕ → ℕ) : (ℕ : Type) ⟶ ℕ := ↾f

-- 大小の並びは、そのまま圏になっている
example (a b : ℕ) (h : a ≤ b) : a ⟶ b :=
  homOfLE h
example (a b : ℕ) (f : a ⟶ b) : a ≤ b :=
  leOfHom f

-- 反対圏
example (X Y : ℕᵒᵖ) (f : X ⟶ Y) : Y.unop ⟶ X.unop :=
  f.unop
