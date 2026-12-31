import Mathlib

-- 『Lean 4ではじめる圏論入門』第4章（本の原稿から書き出したもの）
open CategoryTheory

variable {C : Type} [Category C] {X Y Z : C}

example (i : X ≅ Y) : i.hom ≫ i.inv = 𝟙 X :=
  i.hom_inv_id

example (i : X ≅ Y) (j : Y ≅ Z) : X ≅ Z := i ≪≫ j

example (i : X ≅ Y) : Mono i.hom := inferInstance

-- 一対一対応と、型の圏の同型
example (A B : Type) (e : A ≃ B) : A ≅ B := e.toIso

example (A B : Type) (f : A ⟶ B) :
    Mono f ↔ Function.Injective f :=
  mono_iff_injective f
