import Ken.Ch04

-- 『Lean 4ではじめる圏論入門』第5章（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- 続き：oneTwo_no_iso の下に貼る
structure Functor (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] where
  obj : C → D
  map : {X Y : C} → (X ⟶ Y) → (obj X ⟶ obj Y)
  map_id : ∀ X : C, map (𝟙 X) = 𝟙 (obj X)
  map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    map (f ≫ g) = map f ≫ map g

infixr:26 " ⥤ " => Functor

-- 続き：Functor の下に貼る
def listF : Type u ⥤ Type u where
  obj X := List X
  map f := List.map f
  map_id X := by
    funext l
    exact List.map_id l
  map_comp f g := by -- ①
    funext l
    show l.map (g ∘ f) = (l.map f).map g -- ②
    rw [List.map_map]

namespace Try1
-- 試す
#eval listF.map (fun n : Nat => n * n) [1, 2, 3]
end Try1

-- 続き：listF の下に貼る
def fakeMap (f : Nat → Nat) (l : List Nat) :
    List Nat :=
  (l.map f).reverse

#eval fakeMap (fun x => x) [1, 2, 3]

theorem fake_not_id :
    ¬ ∀ l, fakeMap (fun x => x) l = l := by
  intro h
  exact absurd (h [1, 2]) (by decide)

-- 続き：fake_not_id の下に貼る
def mulF (k : Nat) : LeCat ⥤ LeCat where
  obj n := Nat.mul n k
  map f := ⟨Nat.mul_le_mul_right k f.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def divF (k : Nat) : LeCat ⥤ LeCat where
  obj n := Nat.div n k
  map f := ⟨Nat.div_le_div_right f.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

-- 続き：divF の下に貼る
def iter {S : Type} (T : S → S) : Nat → S → S
  | 0, x => x
  | n + 1, x => iter T n (T x)

theorem iter_add {S : Type} (T : S → S) (m n : Nat)
    (x : S) :
    iter T (m + n) x = iter T n (iter T m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (T x)

def dyn {S : Type} (T : S → S) : Pt ⥤ Type where
  obj _ := S
  map n := iter T n
  map_id _ := rfl
  map_comp m n := by
    funext x
    exact iter_add T m n x

#eval iter (fun x : Nat => 2 * x) 5 1

-- 続き：dyn の下に貼る
section
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

def Functor.mapIso (F : C ⥤ D) {X Y : C} (i : X ≅ Y) :
    F.obj X ≅ F.obj Y where
  hom := F.map i.hom
  inv := F.map i.inv
  hom_inv := by
    rw [← F.map_comp, i.hom_inv, F.map_id]
  inv_hom := by
    rw [← F.map_comp, i.inv_hom, F.map_id]

-- 続き：Functor.mapIso の下に貼る
abbrev Functor.idF (C : Type u₁) [Category.{v₁} C] :
    C ⥤ C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Functor.comp (F : C ⥤ D) (G : D ⥤ E) :
    C ⥤ E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

infixr:80 " ⋙ " => Functor.comp
end

#eval (listF ⋙ listF).map (fun n : Nat => n + 1)
  [[1, 2], [3]]

-- 続き：Functor.comp の下に貼る
-- 「X からの問い」：X の要素に、はい・いいえで答える関数
def ask : Op Type ⥤ Type where
  obj X := X.unop → Bool
  map f := fun q => fun y => q (f y)
  map_id _ := rfl
  map_comp _ _ := rfl

end Ken
