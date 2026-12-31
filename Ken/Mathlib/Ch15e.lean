import Mathlib

-- 『Lean 4ではじめる圏論入門』第15章（本の原稿から書き出したもの）
open CategoryTheory

variable {A : Type} [Category A]

example (a b : A) :
    Nonempty (yoneda.obj a ≅ yoneda.obj b)
      ↔ Nonempty (a ≅ b) := by
  constructor
  · rintro ⟨i⟩
    exact ⟨yoneda.preimageIso i⟩
  · rintro ⟨i⟩
    exact ⟨yoneda.mapIso i⟩
