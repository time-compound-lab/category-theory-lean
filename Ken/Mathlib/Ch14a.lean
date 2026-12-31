import Mathlib

-- 『Lean 4ではじめる圏論入門』第14章（本の原稿から書き出したもの）
open CategoryTheory

variable {C : Type} [Category C]

-- 矢印が同じなら、ものが同じ
noncomputable example (X Y : C)
    (i : yoneda.obj X ≅ yoneda.obj Y) : X ≅ Y :=
  yoneda.preimageIso i

-- yoneda は、射を一本も失わず、増やしもしない
example : (yoneda : C ⥤ Cᵒᵖ ⥤ Type).FullyFaithful :=
  Yoneda.fullyFaithful

-- 左随伴は一つ
example {D : Type} [Category D] {F F' : C ⥤ D}
    {G : D ⥤ C} (a : F ⊣ G) (b : F' ⊣ G) : F ≅ F' :=
  a.leftAdjointUniq b
