import Ken.Ch11

-- 『Lean 4ではじめる圏論入門』第12章（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- 続き：twoTicks の下に貼る
abbrev homF {C : Type u} [Category.{v} C] (X : C) :
    C ⥤ Type v where
  obj Y := X ⟶ Y
  map g := fun f => f ≫ g
  map_id Y := by
    funext f
    exact comp_id f
  map_comp g h := by
    funext f
    exact (assoc f g h).symm

-- 続き：homF の下に貼る
theorem edge_edge (f : Shp.edge ⟶ Shp.edge) :
    f = 𝟙 Shp.edge := by
  cases f
  rfl

theorem edge_vert (f : Shp.edge ⟶ Shp.vert) :
    f = ShpHom.src ∨ f = ShpHom.tgt := by
  cases f
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem vert_edge (f : Shp.vert ⟶ Shp.edge) :
    False := by
  cases f

-- 続き：vert_edge の下に貼る
example (A B : Type) :
    (homF (Op.op A)).obj (Op.op B) = (B ⟶ A) := rfl

example (A B B' : Type) (g : B' ⟶ B) (f : B ⟶ A) :
    (homF (Op.op A)).map (X := Op.op B)
      (Y := Op.op B') g f = g ≫ f := rfl

-- 続き：vert_edge の下に貼る
def idRep :
    homF Unit ≅ Functor.idF Type :=
  isoOfApp
    (fun _ =>
      { hom := fun f => f ()
        inv := fun y => fun _ => y
        hom_inv := rfl
        inv_hom := rfl })
    (fun _ => rfl)

-- 続き：idRep の下に貼る
def forgetRep : homF (freeMon Unit) ≅ forget :=
  isoOfApp
    (fun M =>
      { hom := fun g => g.fn [()]
        inv := fun m => extend fun _ => m
        hom_inv := funext
          (freeForget.equiv Unit M).back_to
        inv_hom := funext fun m => M.mul_one m })
    (fun _ => rfl)

-- 続き：forgetRep の下に貼る
theorem list_not_rep {X : Type}
    (i : homF X ≅ (listF : Type ⥤ Type)) : False := by
  have back : ∀ l : List Unit,
      i.hom.app Unit (i.inv.app Unit l) = l := by
    intro l
    have e := congrArg
      (fun α => NatTrans.app α Unit) i.inv_hom
    exact congrFun e l
  have same : i.inv.app Unit ([] : List Unit)
      = i.inv.app Unit [()] := funext fun _ => rfl
  have bad : ([] : List Unit) = [()] :=
    (back []).symm.trans
      ((congrArg (i.hom.app Unit) same).trans
        (back [()]))
  exact absurd bad (by decide)

end Ken
