import Ken.Ch08

-- 『Lean 4ではじめる圏論入門』第8章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Ans2
-- 練習 8.2 の答え
def appIso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
    (i : F ≅ G) (X : C) : F.obj X ≅ G.obj X where
  hom := i.hom.app X
  inv := i.inv.app X
  hom_inv := by
    exact congrArg (fun α => NatTrans.app α X)
      i.hom_inv
  inv_hom := by
    exact congrArg (fun α => NatTrans.app α X)
      i.inv_hom
end Ans2

namespace Ans3
-- 練習 8.3 の答え
def Equivalence.refl (C : Type u₁) [Category.{v₁} C] :
    Equivalence C C where
  F := Functor.idF C
  G := Functor.idF C
  unit := Iso.refl _
  counit := Iso.refl _
end Ans3

end Ken
