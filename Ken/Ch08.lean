import Ken.Ch07

-- 『Lean 4ではじめる圏論入門』第8章（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- 続き：lastDigit の下に貼る
section
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

instance functorCat : Category (C ⥤ D) where
  Hom F G := NatTrans F G
  id F :=
    { app := fun X => 𝟙 (F.obj X)
      naturality := fun f => by
        rw [comp_id, id_comp] }
  comp α β :=
    { app := fun X => α.app X ≫ β.app X
      naturality := fun f => by -- ①
        rw [← assoc, α.naturality, assoc,
          β.naturality, assoc] }
  id_comp α := NatTrans.ext fun X => id_comp _
  comp_id α := NatTrans.ext fun X => comp_id _
  assoc α β γ := NatTrans.ext fun X => assoc _ _ _

theorem comp_app {F G H : C ⥤ D} (α : F ⟶ G)
    (β : G ⟶ H) (X : C) :
    (α ≫ β).app X = α.app X ≫ β.app X := rfl
end

-- 続き：comp_app の下に貼る
theorem rev_rev :
    (revNat ≫ revNat : (listF : Type ⥤ Type) ⟶ listF)
      = 𝟙 listF := by
  apply NatTrans.ext
  intro X
  funext l
  exact List.reverse_reverse l

-- 続き：rev_rev の下に貼る
def revIso : (listF : Type ⥤ Type) ≅ listF where
  hom := revNat
  inv := revNat
  hom_inv := rev_rev
  inv_hom := rev_rev

-- 続き：revIso の下に貼る
section
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

def isoOfApp {F G : C ⥤ D}
    (i : (X : C) → (F.obj X ≅ G.obj X))
    (h : ∀ {X Y : C} (f : X ⟶ Y),
      F.map f ≫ (i Y).hom = (i X).hom ≫ G.map f) :
    F ≅ G where
  hom :=
    { app := fun X => (i X).hom
      naturality := h }
  inv :=
    { app := fun X => (i X).inv
      naturality := by
        intro X Y f -- ①
        rw [← comp_id (F.map f),
          ← (i Y).hom_inv] -- ②
        rw [← assoc (F.map f), h] -- ③
        rw [assoc, ← assoc] -- ④
        rw [(i X).inv_hom] -- ⑤
        rw [id_comp] }
  hom_inv := NatTrans.ext fun X => (i X).hom_inv
  inv_hom := NatTrans.ext fun X => (i X).inv_hom
end

-- 続き：isoOfApp の下に貼る
section
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

-- 自然変換のあとに、関手 H で写す（内側にかける）
def whiskR {F G : C ⥤ D} (α : F ⟶ G) (H : D ⥤ E) :
    F ⋙ H ⟶ G ⋙ H where
  app X := H.map (α.app X)
  naturality f := by
    show H.map _ ≫ H.map _ = H.map _ ≫ H.map _
    rw [← H.map_comp, ← H.map_comp, α.naturality]

-- 関手 F のあとに、自然変換をかける（外側にかける）
def whiskL (F : C ⥤ D) {H K : D ⥤ E} (β : H ⟶ K) :
    F ⋙ H ⟶ F ⋙ K where
  app X := β.app (F.obj X)
  naturality f := β.naturality (F.map f)

theorem whisk_swap {F G : C ⥤ D} {H K : D ⥤ E}
    (α : F ⟶ G) (β : H ⟶ K) :
    whiskR α H ≫ whiskL G β
      = whiskL F β ≫ whiskR α K :=
  NatTrans.ext fun X => β.naturality (α.app X)
end

#eval (whiskR revNat listF).app Nat [[1, 2], [3]]
#eval (whiskL listF revNat).app Nat [[1, 2], [3]]
#eval (whiskR revNat listF ≫ whiskL listF revNat).app
  Nat [[1, 2], [3]]

-- 続き：whisk_swap の下に貼る
structure Gr where
  V : Type
  E : Type
  s : E → V
  t : E → V

structure GrHom (G H : Gr) where
  onV : G.V → H.V
  onE : G.E → H.E
  src : ∀ e, onV (G.s e) = H.s (onE e)
  tgt : ∀ e, onV (G.t e) = H.t (onE e)

instance : Category Gr where
  Hom := GrHom
  id G :=
    { onV := fun v => v, onE := fun e => e
      src := fun _ => rfl, tgt := fun _ => rfl }
  comp f g :=
    { onV := fun v => g.onV (f.onV v)
      onE := fun e => g.onE (f.onE e)
      src := fun e => by rw [f.src, g.src]
      tgt := fun e => by rw [f.tgt, g.tgt] }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

-- 続き：GrHom の下に貼る
def ofGr : Gr ⥤ (Shp ⥤ Type) where
  obj G := graph G.V G.E G.s G.t
  map f := graphMap f.onE f.onV f.src f.tgt
  map_id G := NatTrans.ext fun X => by
    cases X <;> rfl
  map_comp f g := NatTrans.ext fun X => by
    cases X <;> rfl

def toGr : (Shp ⥤ Type) ⥤ Gr where
  obj F :=
    { V := F.obj .vert, E := F.obj .edge
      s := F.map ShpHom.src
      t := F.map ShpHom.tgt }
  map α :=
    { onV := α.app .vert, onE := α.app .edge
      src := fun e => nat_apply α ShpHom.src e
      tgt := fun e => nat_apply α ShpHom.tgt e }
  map_id _ := rfl
  map_comp _ _ := rfl

-- 続き：toGr の下に貼る
structure Equivalence (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] where
  F : C ⥤ D
  G : D ⥤ C
  unit : Functor.idF C ≅ F ⋙ G
  counit : G ⋙ F ≅ Functor.idF D

-- 続き：Equivalence の下に貼る
def grCounit :
    toGr ⋙ ofGr ≅ Functor.idF (Shp ⥤ Type) :=
  isoOfApp
    (fun F => isoOfApp
      (fun
        | .edge => Iso.refl (F.obj .edge)
        | .vert => Iso.refl (F.obj .vert))
      (fun f => by
        cases f with
        | idE => exact (F.map_id .edge).symm
        | idV => exact (F.map_id .vert).symm
        | src => rfl
        | tgt => rfl))
    (fun α => NatTrans.ext fun X => by
      cases X <;> rfl)

def grEquiv : Equivalence Gr (Shp ⥤ Type) where
  F := ofGr
  G := toGr
  unit := Iso.refl (Functor.idF Gr)
  counit := grCounit

namespace Try1
-- 試す
#check Gr
#check Shp ⥤ Type
example (F G : Shp ⥤ Type) : Type := F ⟶ G
end Try1

end Ken
