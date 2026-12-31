import Ken.Ch06

-- 『Lean 4ではじめる圏論入門』第7章（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Try1
-- 試す
def sq (n : Nat) : Nat := n * n

#eval ([1, 2, 3].map sq).reverse
#eval ([1, 2, 3].reverse).map sq
end Try1

namespace Try2
-- 試す
def sub10 (n : Nat) : Nat := 10 - n

#eval ([3, 1, 2].map sub10).mergeSort
#eval ([3, 1, 2].mergeSort).map sub10
end Try2

-- 続き：shop の下に貼る
section
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

structure NatTrans (F G : C ⥤ D) where
  app : (X : C) → (F.obj X ⟶ G.obj X)
  naturality : ∀ {X Y : C} (f : X ⟶ Y),
    F.map f ≫ app Y = app X ≫ G.map f

theorem NatTrans.ext {F G : C ⥤ D}
    {α β : NatTrans F G}
    (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α with
  | mk a ha =>
    cases β with
    | mk b hb =>
      have e : a = b := funext h
      subst e
      rfl

theorem nat_apply {F G : C ⥤ Type v}
    (α : NatTrans F G) {X Y : C}
    (f : X ⟶ Y) (x : F.obj X) :
    α.app Y (F.map f x) = G.map f (α.app X x) :=
  congrFun (α.naturality f) x
end

-- 続き：nat_apply の下に貼る
def revNat :
    NatTrans (listF : Type ⥤ Type) listF where
  app X := fun l => l.reverse
  naturality f := by
    funext l
    exact List.map_reverse.symm

-- 続き：revNat の下に貼る
def swap2 : List Nat → List Nat
  | [a, b] => if a ≤ b then [a, b] else [b, a]
  | l => l

theorem swap2_not_natural :
    ¬ ∀ (f : Nat → Nat) (l : List Nat),
      swap2 (l.map f) = (swap2 l).map f := by
  intro h
  exact absurd (h (fun n => 10 - n) [1, 2])
    (by decide)

-- 続き：swap2_not_natural の下に貼る
def graphMap {V E V' E' : Type}
    {s t : E → V} {s' t' : E' → V'}
    (onE : E → E') (onV : V → V')
    (hs : ∀ e, onV (s e) = s' (onE e))
    (ht : ∀ e, onV (t e) = t' (onE e)) :
    NatTrans (graph V E s t) (graph V' E' s' t') where
  app
    | .edge => onE
    | .vert => onV
  naturality f := by
    cases f with
    | idE => rfl
    | idV => rfl
    | src => exact funext hs
    | tgt => exact funext ht

namespace Try3
-- 試す
-- 0 から k-1 の色を n 個並べた列、全部
def paints (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (paints k n).flatMap fun l =>
      (List.range k).map fun x => x :: l

-- 矢印 i → i+1 が、違う色どうしの矢印に行く
def good (l : List Nat) : Bool :=
  (List.range l.length).all fun i =>
    l.getD i 0 != l.getD ((i + 1) % l.length) 0

#eval ((paints 3 5).length, (paints 3 5).countP good)
#eval ((paints 2 5).length, (paints 2 5).countP good)
end Try3

-- 続き：graphMap の下に貼る
def leNat (F G : LeCat ⥤ LeCat)
    (h : ∀ n, F.obj n ⟶ G.obj n) : NatTrans F G where
  app := h
  naturality _ := le_eq _ _

-- 続き：leNat の下に貼る
theorem iter_map {S S' : Type} {T : S → S}
    {T' : S' → S'} (h : S → S')
    (step : ∀ x, h (T x) = T' (h x))
    (n : Nat) (x : S) :
    h (iter T n x) = iter T' n (h x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show h (iter T n (T x))
      = iter T' n (T' (h x)) -- ①
    rw [ih, step]

def dynMap {S S' : Type} {T : S → S}
    {T' : S' → S'} (h : S → S')
    (step : ∀ x, h (T x) = T' (h x)) :
    NatTrans (dyn T) (dyn T') where
  app _ := h
  naturality n := funext (iter_map h step n)

-- 続き：dynMap の下に貼る
def lastDigit : NatTrans
    (dyn fun n : Nat => n + 7)
    (dyn fun d : Nat => (d + 7) % 10) :=
  dynMap (fun n => n % 10) (by
    intro n
    show (n + 7) % 10 = (n % 10 + 7) % 10
    omega)

end Ken
