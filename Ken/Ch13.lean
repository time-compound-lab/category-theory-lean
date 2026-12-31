import Ken.Ch12

-- 『Lean 4ではじめる圏論入門』第13章（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Try1
-- 試す
def es : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 0), (2, 3),
   (3, 4), (4, 3), (1, 1)]

-- 候補：e は矢印、a は左の点、b は右の点の行き先
def cands : List ((Nat × Nat) × Nat × Nat) :=
  es.flatMap fun e =>
    (List.range 5).flatMap fun a =>
      (List.range 5).map fun b => (e, a, b)

-- つながりが壊れない：e の始点が a で、終点が b
def ok : (Nat × Nat) × Nat × Nat → Bool
  | (e, a, b) => e.1 == a && e.2 == b

#eval cands.length
#eval (cands.filter ok).length
#eval cands.filter ok
end Try1

-- 続き：list_not_rep の下に貼る
variable {C : Type u} [Category.{v} C]
variable {X : C} {F : C ⥤ Type v}

def toElem (α : homF X ⟶ F) : F.obj X :=
  α.app X (𝟙 X)

-- 続き：toElem の下に貼る
def ofElem (x : F.obj X) : homF X ⟶ F where
  app Y := fun f => F.map f x
  naturality {Y Z} g := by -- ①
    funext f
    exact congrFun (F.map_comp f g) x

-- 続き：ofElem の下に貼る
theorem toElem_ofElem (x : F.obj X) :
    toElem (ofElem x) = x := by
  show F.map (𝟙 X) x = x
  rw [F.map_id]
  rfl

-- 続き：toElem_ofElem の下に貼る
theorem app_eq {Y : C} (α : homF X ⟶ F) (f : X ⟶ Y) :
    α.app Y f = F.map f (toElem α) := by
  have h : α.app Y (𝟙 X ≫ f)
      = F.map f (α.app X (𝟙 X)) :=
    congrFun (α.naturality f)
      (𝟙 X) -- ①
  rw [id_comp] at h -- ②
  exact h

-- 続き：app_eq の下に貼る
theorem ofElem_toElem (α : homF X ⟶ F) :
    ofElem (toElem α) = α := by
  apply NatTrans.ext
  intro Y
  funext f -- ①
  exact (app_eq α f).symm

-- 続き：ofElem_toElem の下に貼る
def yoneda (X : C) (F : C ⥤ Type v) :
    (homF X ⟶ F) ≃ F.obj X where
  to := toElem
  back := ofElem
  back_to := ofElem_toElem
  to_back := toElem_ofElem

#print axioms yoneda

namespace Try2
-- 試す
def next (x : Nat) : Nat := (x * x + 1) % 10

-- 0 から 9 を n 個並べた列、全部
def seqs : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (seqs n).flatMap fun l =>
      (List.range 10).map fun x => x :: l

-- となり合う数が、いつも規則どおり
def obeys : List Nat → Bool
  | x :: y :: l => y == next x && obeys (y :: l)
  | _ => true

#eval (seqs 5).length
#eval ((seqs 5).filter obeys).length
#eval (seqs 5).filter fun l =>
  obeys l && l.head? == some 3
end Try2

-- 続き：yoneda の下に貼る
def secret (β : Type) (k : Nat → β) : List β :=
  [k 3, k 1, k 4]

#eval secret String fun n => s!"{n}個"
#eval secret Bool fun n => n > 2
#eval secret Nat id

-- 続き：secret の下に貼る
example (β γ : Type) (k : Nat → β) (g : β → γ) :
    (secret β k).map g
      = secret γ (fun n => g (k n)) := rfl

def hide (l : List Nat) : homF Nat ⟶ listF := ofElem l

example (l : List Nat) (β : Type) (k : Nat → β) :
    (hide l).app β k = l.map k := rfl

example (l : List Nat) : (hide l).app Nat id = l :=
  toElem_ofElem (F := listF) l

-- 続き：hide の下に貼る
open Classical in
noncomputable def odd (β : Type) (k : Nat → β) :
    List β :=
  if β = Nat then [] else [k 7]

theorem odd_nat : odd Nat id = [] := by
  simp [odd]

theorem bool_ne_nat : Bool ≠ Nat := by
  intro h
  have two : ∀ a b c : Bool,
      a = b ∨ b = c ∨ a = c := by decide
  rw [h] at two
  exact absurd (two 0 1 2) (by decide)

theorem odd_bool (k : Nat → Bool) :
    odd Bool k = [k 7] := by
  simp [odd, bool_ne_nat]

namespace Try3
-- 試す
#print axioms odd
end Try3

-- 続き：odd_bool の下に貼る
def yonedaOp (A : C) (P : Op C ⥤ Type v) :
    (homF (Op.op A) ⟶ P) ≃ P.obj (Op.op A) :=
  yoneda (Op.op A) P

example (A B : C) :
    (homF (Op.op A)).obj (Op.op B) = (B ⟶ A) := rfl

-- 続き：yonedaOp の下に貼る
-- 相手の関手を F から G に取り替える
theorem toElem_comp {G : C ⥤ Type v}
    (α : homF X ⟶ F) (β : F ⟶ G) :
    toElem (α ≫ β) = β.app X (toElem α) := rfl

-- 射 f : X ⟶ Y の前つなぎ：Hom(Y, -) から Hom(X, -) へ
def pre {X Y : C} (f : X ⟶ Y) : homF Y ⟶ homF X where
  app Z := fun g => f ≫ g
  naturality h := by
    funext g
    exact (assoc f g h).symm

-- 対象を X から Y に取り替える
theorem toElem_pre {X Y : C} (f : X ⟶ Y)
    (α : homF X ⟶ F) :
    toElem (pre f ≫ α) = F.map f (toElem α) := by
  show α.app Y (f ≫ 𝟙 Y) = F.map f (toElem α)
  rw [comp_id]
  exact app_eq α f

end Ken
