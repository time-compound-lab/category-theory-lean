-- 『Lean 4ではじめる圏論入門』第3章（本の原稿から書き出したもの）
namespace Ken

namespace Try1
-- 試す
#check Nat
#check Type
#check Type 1
#check Type → Type
end Try1

-- 新しい画面

universe v u v₁ u₁ v₂ u₂ v₃ u₃

class Category (C : Type u) where
  Hom : C → C → Type v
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

open Category (id_comp comp_id assoc)

-- 続き：Category の下に貼る
instance typeCat : Category.{u} (Type u) where
  Hom X Y := X → Y
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

example (A B C : Type) (f : A ⟶ B) (g : B ⟶ C)
    (x : A) : (f ≫ g) x = g (f x) := rfl

-- 続き：typeCat の下に貼る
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
def LeCat := Nat

instance : Category LeCat where
  Hom a b := PLift (@LE.le Nat _ a b)
  id a := ⟨Nat.le_refl a⟩
  comp f g := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def DvdCat := Nat

instance : Category DvdCat where
  Hom a b := PLift (@Dvd.dvd Nat _ a b)
  id a := ⟨Nat.dvd_refl a⟩
  comp f g := ⟨Nat.dvd_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

-- 続き：DvdCat の下に貼る
theorem le_eq {a b : LeCat}
    (f g : a ⟶ b) : f = g := by
  cases f
  cases g
  rfl

theorem dvd_eq {a b : DvdCat}
    (f g : a ⟶ b) : f = g := by
  cases f
  cases g
  rfl

-- 続き：dvd_eq の下に貼る
structure Op (C : Type u) where
  op ::
  unop : C

instance {C : Type u} [Category.{v} C] :
    Category.{v} (Op C) where
  Hom X Y := Y.unop ⟶ X.unop
  id X := 𝟙 X.unop
  comp f g := g ≫ f
  id_comp f := comp_id f
  comp_id f := id_comp f
  assoc f g h := (assoc h g f).symm

end Ken
