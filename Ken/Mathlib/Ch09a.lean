import Mathlib

-- 『Lean 4ではじめる圏論入門』第9章（本の原稿から書き出したもの）
open CategoryTheory Limits

variable {C : Type} [Category C] [HasBinaryProducts C]
  {T A B : C}

noncomputable example (f : T ⟶ A) (g : T ⟶ B) :
    T ⟶ A ⨯ B :=
  prod.lift f g

example (f : T ⟶ A) (g : T ⟶ B) :
    prod.lift f g ≫ prod.fst = f :=
  prod.lift_fst f g

example (h k : T ⟶ A ⨯ B)
    (h1 : h ≫ prod.fst = k ≫ prod.fst)
    (h2 : h ≫ prod.snd = k ≫ prod.snd) : h = k :=
  Limits.prod.hom_ext h1 h2
