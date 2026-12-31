import Ken.Ch09

-- 『Lean 4ではじめる圏論入門』第10章（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Try1
-- 試す
#eval (List.range 50).all fun n =>
  (List.range 50).all fun y =>
    decide (n * 7 ≤ y) == decide (n ≤ y / 7)
-- 切り上げで割ると、どうなるか
#eval (List.range 50).all fun n =>
  (List.range 50).all fun y =>
    decide (n * 7 ≤ y) == decide (n ≤ (y + 6) / 7)
end Try1

-- 続き：join_uniq の下に貼る
section
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

structure Adjunction (F : C ⥤ D) (G : D ⥤ C) where
  equiv : (X : C) → (Y : D) →
    (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y)
  natL : ∀ {X X' : C} {Y : D}
    (f : X' ⟶ X) (g : F.obj X ⟶ Y),
    (equiv X' Y).to (F.map f ≫ g)
      = f ≫ (equiv X Y).to g
  natR : ∀ {X : C} {Y Y' : D}
    (g : F.obj X ⟶ Y) (h : Y ⟶ Y'),
    (equiv X Y').to (g ≫ h)
      = (equiv X Y).to g ≫ G.map h

infix:15 " ⊣ " => Adjunction
end

-- 続き：Adjunction の下に貼る
def mulDiv (k : Nat) (hk : 0 < k) :
    mulF k ⊣ divF k where
  equiv _ _ :=
    { to := fun h =>
        ⟨(Nat.le_div_iff_mul_le hk).mpr h.down⟩
      back := fun h =>
        ⟨(Nat.le_div_iff_mul_le hk).mp h.down⟩
      back_to := fun _ => rfl
      to_back := fun _ => rfl }
  natL _ _ := rfl
  natR _ _ := rfl

-- 続き：mulDiv の下に貼る
def withA (A : Type) : Type ⥤ Type where
  obj X := X × A
  map f := fun p => (f p.1, p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def fromA (A : Type) : Type ⥤ Type where
  obj Y := A → Y
  map g := fun h => fun a => g (h a)
  map_id _ := rfl
  map_comp _ _ := rfl

def curryAdj (A : Type) : withA A ⊣ fromA A where
  equiv _ _ :=
    { to := fun g => fun x a => g (x, a)
      back := fun h => fun p => h p.1 p.2
      back_to := fun _ => rfl
      to_back := fun _ => rfl }
  natL _ _ := rfl
  natR _ _ := rfl

-- 続き：curryAdj の下に貼る
structure Mon where
  carrier : Type
  mul : carrier → carrier → carrier
  one : carrier
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_assoc : ∀ a b c,
    mul (mul a b) c = mul a (mul b c)

structure MonHom (M N : Mon) where
  fn : M.carrier → N.carrier
  map_one : fn M.one = N.one
  map_mul : ∀ a b,
    fn (M.mul a b) = N.mul (fn a) (fn b)

theorem MonHom.ext {M N : Mon} {f g : MonHom M N}
    (h : ∀ a, f.fn a = g.fn a) : f = g := by
  cases f
  cases g
  congr
  exact funext h

-- 続き：MonHom.ext の下に貼る
instance : Category Mon where
  Hom := MonHom
  id M :=
    { fn := fun a => a
      map_one := rfl, map_mul := fun _ _ => rfl }
  comp f g :=
    { fn := fun a => g.fn (f.fn a)
      map_one := by rw [f.map_one, g.map_one]
      map_mul := fun a b => by
        rw [f.map_mul, g.map_mul] }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def forget : Mon ⥤ Type where
  obj M := M.carrier
  map f := f.fn
  map_id _ := rfl
  map_comp _ _ := rfl

-- 続き：forget の下に貼る
def freeMon (X : Type) : Mon where
  carrier := List X
  mul := List.append
  one := []
  one_mul := List.nil_append
  mul_one := List.append_nil
  mul_assoc := List.append_assoc

def free : Type ⥤ Mon where
  obj := freeMon
  map f :=
    { fn := List.map f
      map_one := rfl
      map_mul := fun _ _ => List.map_append }
  map_id _ := MonHom.ext fun l => List.map_id l
  map_comp f g := MonHom.ext fun l =>
    (List.map_map (g := g) (f := f) (l := l)).symm

-- 続き：free の下に貼る
def foldMon {X : Type} (M : Mon) (h : X → M.carrier) :
    List X → M.carrier
  | [] => M.one
  | x :: l => M.mul (h x) (foldMon M h l)

theorem foldMon_append {X : Type} (M : Mon)
    (h : X → M.carrier) (l m : List X) :
    foldMon M h (l ++ m)
      = M.mul (foldMon M h l) (foldMon M h m) := by
  induction l with
  | nil => exact (M.one_mul _).symm
  | cons x l ih =>
    show M.mul (h x) (foldMon M h (l ++ m)) = _
    rw [ih]
    exact (M.mul_assoc _ _ _).symm

def extend {X : Type} {M : Mon} (h : X → M.carrier) :
    freeMon X ⟶ M where
  fn := foldMon M h
  map_one := rfl
  map_mul := foldMon_append M h

-- 続き：extend の下に貼る
theorem hom_eq_fold {X : Type} {M : Mon}
    (g : freeMon X ⟶ M) (l : List X) :
    foldMon M (fun x => g.fn [x]) l = g.fn l := by
  induction l with
  | nil => exact g.map_one.symm
  | cons x l ih =>
    show M.mul (g.fn [x]) _ = _
    rw [ih]
    exact (g.map_mul [x] l).symm

def freeForget : free ⊣ forget where
  equiv _ M :=
    { to := fun g => fun x => g.fn [x]
      back := fun h => extend h
      back_to := fun g => MonHom.ext (hom_eq_fold g)
      to_back := fun h =>
        funext fun x => M.mul_one (h x) }
  natL _ _ := rfl
  natR _ _ := rfl

-- 続き：freeForget の下に貼る
def addMon : Mon where
  carrier := Nat
  mul := Nat.add
  one := 0
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero
  mul_assoc := Nat.add_assoc

-- どの要素も 1 に送る
def lenHom : freeMon String ⟶ addMon :=
  (freeForget.equiv String addMon).back
    fun _ => (1 : Nat)

-- 文字列を、その長さに送る
def totalHom : freeMon String ⟶ addMon :=
  (freeForget.equiv String addMon).back String.length

def len : List String → Nat := lenHom.fn
def total : List String → Nat := totalHom.fn

#eval len ["圏", "関手", "自然変換"]
#eval total ["圏", "関手", "自然変換"]

end Ken
