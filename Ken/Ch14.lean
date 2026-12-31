import Ken.Ch13

-- 『Lean 4ではじめる圏論入門』第14章（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)
variable {C : Type u} [Category.{v} C]
variable {X : C} {F : C ⥤ Type v}

-- 続き：toElem_pre の下に貼る
def homHom (X Y : C) :
    (homF X ⟶ homF Y) ≃ (Y ⟶ X) :=
  yoneda X (homF Y)

theorem all_pre {X Y : C} (α : homF X ⟶ homF Y) :
    pre (toElem α) = α :=
  ofElem_toElem α

-- 続き：all_pre の下に貼る
theorem toElem_hom {X Y Z : C}
    (α : homF X ⟶ homF Y) (β : homF Y ⟶ homF Z) :
    toElem (α ≫ β) = toElem β ≫ toElem α :=
  app_eq β (toElem α)

-- 続き：toElem_hom の下に貼る
def isoOfHom {X Y : C} (i : homF X ≅ homF Y) :
    X ≅ Y where
  hom := toElem i.inv
  inv := toElem i.hom
  hom_inv := by -- ①
    rw [← toElem_hom, i.hom_inv]
    rfl
  inv_hom := by
    rw [← toElem_hom, i.inv_hom]
    rfl

-- 続き：isoOfHom の下に貼る
theorem dvd_yoneda {a b : Nat}
    (h : ∀ t, t ∣ a ↔ t ∣ b) : a = b :=
  Nat.dvd_antisymm
    ((h a).mp (Nat.dvd_refl a))
    ((h b).mpr (Nat.dvd_refl b))

theorem le_yoneda {a b : Nat}
    (h : ∀ t, t ≤ a ↔ t ≤ b) : a = b :=
  Nat.le_antisymm
    ((h a).mp (Nat.le_refl a))
    ((h b).mpr (Nat.le_refl b))

theorem gcd_assoc' (a b c : Nat) :
    Nat.gcd (Nat.gcd a b) c
      = Nat.gcd a (Nat.gcd b c) := by
  apply dvd_yoneda
  intro t
  rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff,
    Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, and_assoc]

-- 続き：gcd_assoc' の下に貼る
section
variable {A : Type u₁} [Category.{v} A]
variable {B : Type u₂} [Category.{v} B]
variable {F F' : A ⥤ B} {G : B ⥤ A}

def via (a : F ⊣ G) (b : F' ⊣ G) (X : A) :
    homF (F.obj X) ⟶ homF (F'.obj X) where
  app Y := fun g =>
    (b.equiv X Y).back ((a.equiv X Y).to g)
  naturality {Y Z} h := by
    funext g
    apply to_inj b
    show (b.equiv X Z).to ((b.equiv X Z).back
        ((a.equiv X Z).to (g ≫ h)))
      = (b.equiv X Z).to ((b.equiv X Y).back
        ((a.equiv X Y).to g) ≫ h)
    rw [Bij.to_back, a.natR, b.natR, Bij.to_back]

theorem via_via (a : F ⊣ G) (b : F' ⊣ G) (X : A) :
    via a b X ≫ via b a X = 𝟙 _ := by
  apply NatTrans.ext
  intro Y
  funext g
  show (a.equiv X Y).back ((b.equiv X Y).to
    ((b.equiv X Y).back ((a.equiv X Y).to g))) = g
  rw [Bij.to_back, Bij.back_to]

def leftUnique (a : F ⊣ G) (b : F' ⊣ G) (X : A) :
    F.obj X ≅ F'.obj X :=
  isoOfHom
    { hom := via a b X
      inv := via b a X
      hom_inv := via_via a b X
      inv_hom := via_via b a X }
end

-- 続き：leftUnique の下に貼る
def act (M : Mon) (a : M.carrier) :
    M.carrier → M.carrier :=
  fun x => M.mul x a

theorem act_mul (M : Mon) (a b : M.carrier) :
    act M (M.mul a b)
      = fun x => act M b (act M a x) :=
  funext fun x => (M.mul_assoc x a b).symm

theorem act_inj (M : Mon) {a b : M.carrier}
    (h : act M a = act M b) : a = b := by
  have e : M.mul M.one a = M.mul M.one b :=
    congrFun h M.one
  rw [M.one_mul, M.one_mul] at e
  exact e

-- 前からの掛け算と入れ替えられる関数は、act しかない
theorem only_act (M : Mon) (φ : M.carrier → M.carrier)
    (h : ∀ a x, φ (M.mul a x) = M.mul a (φ x)) :
    φ = act M (φ M.one) := by
  funext x
  show φ x = M.mul x (φ M.one)
  rw [← h, M.mul_one]

namespace Try1
-- 試す
-- 組の二つ目に、たどった回数を記録する
def slowRev : List Nat → List Nat × Nat
  | [] => ([], 0)
  | x :: l =>
    let (r, c) := slowRev l
    (r ++ [x], c + r.length + 1)

-- リストを「後ろに k をつなぐ関数」に替えたもの
def fastRev : List Nat → List Nat → List Nat × Nat
  | [], k => (k, 0)
  | x :: l, k =>
    let (r, c) := fastRev l (x :: k)
    (r, c + 1)

#eval (slowRev [1, 2, 3, 4]).1
#eval (fastRev [1, 2, 3, 4] []).1
#eval (slowRev (List.range 100)).2
#eval (fastRev (List.range 100) []).2
end Try1

end Ken
