import Ken.Ch08

-- 『Lean 4ではじめる圏論入門』第9章（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Try1
-- 試す
#eval (2 ^ 3 * 2 ^ 3, 4 ^ 3)
#eval (List.range 40).filter fun t =>
  12 % t == 0 && 18 % t == 0
#eval (List.range 40).filter fun t => 6 % t == 0
end Try1

-- 続き：grEquiv の下に貼る
section
variable {C : Type u} [Category.{v} C]

structure IsProd {A B P : C}
    (p : P ⟶ A) (q : P ⟶ B) where
  pair : {T : C} → (T ⟶ A) → (T ⟶ B) → (T ⟶ P)
  pair_fst : ∀ {T : C} (f : T ⟶ A) (g : T ⟶ B),
    pair f g ≫ p = f
  pair_snd : ∀ {T : C} (f : T ⟶ A) (g : T ⟶ B),
    pair f g ≫ q = g
  uniq : ∀ {T : C} (h k : T ⟶ P),
    h ≫ p = k ≫ p → h ≫ q = k ≫ q → h = k
end

-- 続き：IsProd の下に貼る
def fst {A B : Type u} : A × B ⟶ A := fun x => x.1
def snd {A B : Type u} : A × B ⟶ B := fun x => x.2

def typeProd (A B : Type u) :
    IsProd (fst : A × B ⟶ A) snd where
  pair f g := fun t => (f t, g t)
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  uniq h k h1 h2 := by
    funext t
    exact Prod.ext (congrFun h1 t) (congrFun h2 t)

-- 続き：typeProd の下に貼る
def num (n : Nat) : DvdCat := n

def gcd (a b : DvdCat) : DvdCat := Nat.gcd a b
def gcdL (a b : DvdCat) : gcd a b ⟶ a :=
  ⟨Nat.gcd_dvd_left a b⟩
def gcdR (a b : DvdCat) : gcd a b ⟶ b :=
  ⟨Nat.gcd_dvd_right a b⟩

def gcdProd (a b : DvdCat) :
    IsProd (gcdL a b) (gcdR a b) where
  pair f g := ⟨Nat.dvd_gcd f.down g.down⟩
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  uniq h k _ _ := dvd_eq h k

-- 続き：gcdProd の下に貼る
section
variable {C : Type u} [Category.{v} C]

def prodUnique {A B P Q : C}
    {p : P ⟶ A} {q : P ⟶ B}
    {p' : Q ⟶ A} {q' : Q ⟶ B}
    (hP : IsProd p q) (hQ : IsProd p' q') :
    P ≅ Q where
  hom := hQ.pair p q
  inv := hP.pair p' q'
  hom_inv := by
    apply hP.uniq -- ①
    · rw [assoc, hP.pair_fst, hQ.pair_fst, id_comp]
    · rw [assoc, hP.pair_snd, hQ.pair_snd, id_comp]
  inv_hom := by
    apply hQ.uniq
    · rw [assoc, hQ.pair_fst, hP.pair_fst, id_comp]
    · rw [assoc, hQ.pair_snd, hP.pair_snd, id_comp]
end

-- 続き：prodUnique の下に貼る
structure IsTerminal {C : Type u} [Category.{v} C]
    (T : C) where
  to : (X : C) → (X ⟶ T)
  uniq : ∀ {X : C} (f g : X ⟶ T), f = g

def unitTerminal : IsTerminal (Unit : Type) where
  to _ := fun _ => ()
  uniq _ _ := funext fun _ => rfl

def zeroTerminal :
    IsTerminal (num 0) where
  to X := ⟨Nat.dvd_zero X⟩
  uniq f g := dvd_eq f g

-- 続き：zeroTerminal の下に貼る
def inl {A B : Type u} :
    Op.op (A ⊕ B) ⟶ Op.op A := fun a => Sum.inl a
def inr {A B : Type u} :
    Op.op (A ⊕ B) ⟶ Op.op B := fun b => Sum.inr b

def typeSum (A B : Type u) :
    IsProd (inl : Op.op (A ⊕ B) ⟶ Op.op A) inr where
  pair f g := fun
    | .inl a => f a
    | .inr b => g b
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  uniq h k h1 h2 := by
    funext x
    cases x with
    | inl a => exact congrFun h1 a
    | inr b => exact congrFun h2 b

-- 続き：typeSum の下に貼る
def Join {A B S : Type}
    (f : A → S) (g : B → S) : Type :=
  { x : A × B // f x.1 = g x.2 }

def joinPair {A B S T : Type} {f : A → S} {g : B → S}
    (h : T → A) (k : T → B)
    (e : ∀ t, f (h t) = g (k t)) :
    T → Join f g :=
  fun t => ⟨(h t, k t), e t⟩

theorem join_uniq {A B S T : Type}
    {f : A → S} {g : B → S} (m n : T → Join f g)
    (h1 : ∀ t, (m t).1.1 = (n t).1.1)
    (h2 : ∀ t, (m t).1.2 = (n t).1.2) : m = n := by
  funext t
  exact Subtype.ext (Prod.ext (h1 t) (h2 t))

end Ken
