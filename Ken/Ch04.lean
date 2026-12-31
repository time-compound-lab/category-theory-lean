import Ken.Ch03

-- 『Lean 4ではじめる圏論入門』第4章（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- 続き：Op の下に貼る
section
variable {C : Type u} [Category.{v} C]

structure Iso (X Y : C) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  hom_inv : hom ≫ inv = 𝟙 X
  inv_hom : inv ≫ hom = 𝟙 Y
end

infix:10 " ≅ " => Iso

def swapIso : (Nat × Bool) ≅ (Bool × Nat) where
  hom := fun p => (p.2, p.1)
  inv := fun q => (q.2, q.1)
  hom_inv := rfl
  inv_hom := rfl

#eval swapIso.hom (3, true)

namespace Try1
-- 試す
-- 0,1,2 から 0,1,2 への関数を、[0の行き先, 1の, 2の] で書く
def fns : List (List Nat) :=
  [0, 1, 2].flatMap fun a =>
    [0, 1, 2].flatMap fun b =>
      [0, 1, 2].map fun c => [a, b, c]

-- f のあとに g をする
def after (f g : List Nat) : List Nat :=
  f.map fun y => g.getD y 0

def canReturn (f : List Nat) : Bool :=
  fns.any fun g =>
    after f g == [0, 1, 2] && after g f == [0, 1, 2]

#eval fns.length
#eval (fns.filter canReturn).length
#eval fns.filter canReturn
end Try1

-- 続き：swapIso の下に貼る
section
variable {C : Type u} [Category.{v} C]

theorem inv_unique {X Y : C} {f : X ⟶ Y} {g h : Y ⟶ X}
    (hg : g ≫ f = 𝟙 Y) (hh : f ≫ h = 𝟙 X) :
    g = h := by
  rw [← comp_id g, ← hh, ← assoc, hg, id_comp]

def Iso.refl (X : C) : X ≅ X where
  hom := 𝟙 X
  inv := 𝟙 X
  hom_inv := id_comp _
  inv_hom := id_comp _

def Iso.symm {X Y : C} (i : X ≅ Y) : Y ≅ X where
  hom := i.inv
  inv := i.hom
  hom_inv := i.inv_hom
  inv_hom := i.hom_inv

-- 続き：Iso.symm の下に貼る
def Iso.trans {X Y Z : C}
    (i : X ≅ Y) (j : Y ≅ Z) : X ≅ Z where
  hom := i.hom ≫ j.hom
  inv := j.inv ≫ i.inv
  hom_inv := by -- ①
    rw [assoc, ← assoc j.hom, j.hom_inv, id_comp]
    exact i.hom_inv
  inv_hom := by
    rw [assoc, ← assoc i.inv, i.inv_hom, id_comp]
    exact j.inv_hom
end

-- 続き：Iso.trans の下に貼る
structure Bij (A : Type u) (B : Type v) where
  to : A → B
  back : B → A
  back_to : ∀ a, back (to a) = a
  to_back : ∀ b, to (back b) = b

infix:25 " ≃ " => Bij

def bijOfIso {A B : Type u} (i : A ≅ B) : A ≃ B where
  to := i.hom
  back := i.inv
  back_to a := congrFun i.hom_inv a
  to_back b := congrFun i.inv_hom b

def isoOfBij {A B : Type u} (b : A ≃ B) : A ≅ B where
  hom := b.to
  inv := b.back
  hom_inv := by
    funext a
    exact b.back_to a
  inv_hom := by
    funext x
    exact b.to_back x

-- 続き：isoOfBij の下に貼る
theorem le_iso_eq {a b : LeCat} (i : a ≅ b) :
    a = b :=
  Nat.le_antisymm i.hom.down i.inv.down

theorem dvd_iso_eq {a b : DvdCat} (i : a ≅ b) :
    a = b :=
  Nat.dvd_antisymm i.hom.down i.inv.down

-- 続き：dvd_iso_eq の下に貼る
theorem pt_iso (i : Pt.star ≅ Pt.star) :
    i.hom = (0 : Nat) := by
  have h : Nat.add i.hom i.inv = 0 := i.hom_inv
  exact Nat.eq_zero_of_add_eq_zero_right h

-- 続き：pt_iso の下に貼る
section
variable {C : Type u} [Category.{v} C]

def Mono {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ {Z : C} (g h : Z ⟶ X), g ≫ f = h ≫ f → g = h

def Epi {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ {Z : C} (g h : Y ⟶ Z), f ≫ g = f ≫ h → g = h

theorem mono_of_iso {X Y : C} (i : X ≅ Y) :
    Mono i.hom := by
  intro Z g h e
  rw [← comp_id g, ← i.hom_inv, ← assoc, e, assoc,
    i.hom_inv, comp_id]
end

-- 続き：mono_of_iso の下に貼る
theorem inj_of_mono {X Y : Type} (f : X ⟶ Y)
    (hf : Mono f) (a b : X) (h : f a = f b) :
    a = b := by
  have key := hf (fun _ : Unit => a) (fun _ => b) (by
    funext u
    exact h)
  exact congrFun key ()

-- 続き：inj_of_mono の下に貼る
theorem surj_of_epi {X Y : Type} (f : X ⟶ Y)
    (hf : Epi f) (y : Y) : ∃ x, f x = y := by
  have key := hf (fun b => ∃ x, f x = b)
    (fun _ => True) (by
      funext x
      exact propext
        ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩)
  rw [congrFun key y]
  trivial

-- 続き：surj_of_epi の下に貼る
def one : LeCat := (1 : Nat)
def two : LeCat := (2 : Nat)

def oneTwo : one ⟶ two := ⟨Nat.le_succ 1⟩

theorem oneTwo_mono : Mono oneTwo :=
  fun g h _ => le_eq g h

theorem oneTwo_epi : Epi oneTwo :=
  fun g h _ => le_eq g h

theorem oneTwo_no_iso (i : one ≅ two) : False :=
  Nat.not_succ_le_self 1 i.inv.down

end Ken
