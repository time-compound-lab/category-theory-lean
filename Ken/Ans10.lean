import Ken.Ch10

-- 『Lean 4ではじめる圏論入門』第10章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Ans2
-- 練習 10.2 の答え
theorem sub_add_iff (n y : Nat) :
    n - 3 ≤ y ↔ n ≤ y + 3 := by
  omega
end Ans2

namespace Ans3
-- 練習 10.3 の答え
def adjTo {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    {F : C ⥤ D} {G : D ⥤ C}
    {F' : D ⥤ E} {G' : E ⥤ D}
    (a : F ⊣ G) (b : F' ⊣ G') (X : C) (Z : E) :
    ((F ⋙ F').obj X ⟶ Z) →
      (X ⟶ (G' ⋙ G).obj Z) :=
  fun g => (a.equiv X (G'.obj Z)).to
    ((b.equiv (F.obj X) Z).to g)
end Ans3

end Ken
