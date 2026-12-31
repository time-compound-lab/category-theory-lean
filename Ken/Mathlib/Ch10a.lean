import Mathlib

-- 『Lean 4ではじめる圏論入門』第10章（本の原稿から書き出したもの）
open CategoryTheory

variable {C D : Type} [Category C] [Category D]
  {F : C ⥤ D} {G : D ⥤ C}

example (adj : F ⊣ G) (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y) :=
  adj.homEquiv X Y

-- 大小の並びの随伴は、ガロア接続
example (k : ℕ) (hk : 0 < k) :
    GaloisConnection (fun n => n * k)
      (fun y => y / k) :=
  fun _ _ => (Nat.le_div_iff_mul_le hk).symm

-- 自由モノイドの普遍性
example (X M : Type) [Monoid M] :
    (X → M) ≃ (FreeMonoid X →* M) :=
  FreeMonoid.lift
