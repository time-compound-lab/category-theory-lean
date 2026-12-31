-- 『Lean 4ではじめる圏論入門』第2章（本の原稿から書き出したもの）
namespace Ch02

-- 新しい画面
class Category (C : Type) where
  Hom : C → C → Type
  id : (X : C) → Hom X X
  comp : {X Y Z : C} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : C} (f : Hom X Y),
    comp (id X) f = f
  comp_id : ∀ {X Y : C} (f : Hom X Y),
    comp f (id Y) = f
  assoc : ∀ {W X Y Z : C}
    (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

infixr:10 " ⟶ " => Category.Hom
infixr:80 " ≫ " => Category.comp
notation "𝟙" => Category.id

-- 続き：Category の下に貼る
inductive Pt
  | star

instance : Category Pt where
  Hom _ _ := Nat
  id _ := 0
  comp m n := m + n
  id_comp := Nat.zero_add
  comp_id := Nat.add_zero
  assoc := Nat.add_assoc

-- 続き：Pt の下に貼る
inductive Te
  | nashi | gu | choki | pa
  deriving DecidableEq, Repr

def win : Te → Te → Te
  | .nashi, t => t
  | t, .nashi => t
  | .gu, .choki => .gu
  | .choki, .gu => .gu
  | .choki, .pa => .choki
  | .pa, .choki => .choki
  | .pa, .gu => .pa
  | .gu, .pa => .pa
  | t, _ => t

#eval win (win .gu .choki) .pa
#eval win .gu (win .choki .pa)

-- 続き：win の下に貼る
theorem win_not_assoc :
    ¬ ∀ a b c, win (win a b) c = win a (win b c) := by
  intro h
  exact absurd (h .gu .choki .pa) (by decide)

-- 続き：win_not_assoc の下に貼る
inductive Two
  | a | b

inductive TwoHom : Two → Two → Type
  | idA : TwoHom .a .a
  | idB : TwoHom .b .b
  | go : TwoHom .a .b

instance : Category Two where
  Hom := TwoHom
  id
    | .a => .idA
    | .b => .idB
  comp
    | .idA, g => g
    | .idB, g => g
    | .go, .idB => .go
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by
    cases f <;> cases g <;> cases h <;> rfl

-- 続き：TwoHom の下に貼る
open Category (id_comp comp_id assoc)

theorem same_way {C : Type} [Category C] {A B : C}
    (f : A ⟶ B) (g : B ⟶ A) (h : A ⟶ B)
    (hfg : f ≫ g = 𝟙 A) (hgh : g ≫ h = 𝟙 B) :
    f = h := by
  rw [← comp_id f, ← hgh, ← assoc, hfg, id_comp]

-- 続き：same_way の下に貼る
example (l m n : Nat)
    (h1 : l + m = 0) (h2 : m + n = 0) : l = n :=
  same_way (C := Pt) (A := .star) (B := .star)
    l m n h1 h2

end Ch02
