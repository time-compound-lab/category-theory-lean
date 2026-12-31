import Ken.Ch10

-- 『Lean 4ではじめる圏論入門』第11章（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- 続き：total の下に貼る
section
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {F : C ⥤ D} {G : D ⥤ C}

def Adjunction.unit (adj : F ⊣ G) :
    Functor.idF C ⟶ F ⋙ G where
  app X := (adj.equiv X (F.obj X)).to (𝟙 (F.obj X))
  naturality {X Y} f := by
    show f ≫ (adj.equiv Y (F.obj Y)).to (𝟙 _)
      = (adj.equiv X (F.obj X)).to (𝟙 _)
        ≫ G.map (F.map f)
    rw [← adj.natL, ← adj.natR, comp_id, id_comp]

-- 続き：Adjunction.unit の下に貼る
-- 対応の行きは、単位だけで書ける
theorem to_eq (adj : F ⊣ G) {X : C} {Y : D}
    (g : F.obj X ⟶ Y) :
    (adj.equiv X Y).to g
      = adj.unit.app X ≫ G.map g := by
  show _ = (adj.equiv X (F.obj X)).to (𝟙 _)
    ≫ G.map g
  rw [← adj.natR, id_comp]

-- 行き先が同じなら、もとも同じ
theorem to_inj (adj : F ⊣ G) {X : C} {Y : D}
    {a b : F.obj X ⟶ Y}
    (h : (adj.equiv X Y).to a
      = (adj.equiv X Y).to b) :
    a = b := by
  rw [← (adj.equiv X Y).back_to a, h,
    (adj.equiv X Y).back_to]

-- 続き：to_inj の下に貼る
def Adjunction.counit (adj : F ⊣ G) :
    G ⋙ F ⟶ Functor.idF D where
  app Y := (adj.equiv (G.obj Y) Y).back (𝟙 (G.obj Y))
  naturality {Y Z} g := by
    apply to_inj adj
    show (adj.equiv _ _).to (F.map (G.map g)
        ≫ (adj.equiv _ _).back (𝟙 _))
      = (adj.equiv _ _).to
        ((adj.equiv _ _).back (𝟙 _) ≫ g)
    rw [adj.natL, adj.natR, Bij.to_back, Bij.to_back,
      comp_id, id_comp]

-- 続き：Adjunction.counit の下に貼る
theorem back_eq (adj : F ⊣ G) {X : C} {Y : D}
    (h : X ⟶ G.obj Y) :
    (adj.equiv X Y).back h
      = F.map h ≫ adj.counit.app Y := by
  apply to_inj adj
  show _ = (adj.equiv _ _).to (F.map h
    ≫ (adj.equiv _ _).back (𝟙 _))
  rw [adj.natL, Bij.to_back, Bij.to_back, comp_id]

theorem tri1 (adj : F ⊣ G) (X : C) :
    F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X)
      = 𝟙 (F.obj X) :=
  (back_eq adj _).symm.trans
    ((adj.equiv X (F.obj X)).back_to (𝟙 _))

theorem tri2 (adj : F ⊣ G) (Y : D) :
    adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y)
      = 𝟙 (G.obj Y) :=
  (to_eq adj _).symm.trans
    ((adj.equiv (G.obj Y) Y).to_back (𝟙 _))

-- 続き：tri2 の下に貼る
def adjOf (η : Functor.idF C ⟶ F ⋙ G)
    (ε : G ⋙ F ⟶ Functor.idF D)
    (t1 : ∀ X, F.map (η.app X) ≫ ε.app (F.obj X)
      = 𝟙 _)
    (t2 : ∀ Y, η.app (G.obj Y) ≫ G.map (ε.app Y)
      = 𝟙 _) :
    F ⊣ G where
  equiv X Y :=
    { to := fun g => η.app X ≫ G.map g
      back := fun h => F.map h ≫ ε.app Y
      back_to := fun g => by
        have n : F.map (G.map g) ≫ ε.app Y
          = ε.app (F.obj X) ≫ g := ε.naturality g
        rw [F.map_comp, assoc, n, ← assoc, t1,
          id_comp]
      to_back := fun h => by
        have n : h ≫ η.app (G.obj Y)
          = η.app X ≫ G.map (F.map h) :=
          η.naturality h
        rw [G.map_comp, ← assoc, ← n, assoc, t2,
          comp_id] }
  natL {X X' Y} f g := by
    show η.app X' ≫ G.map (F.map f ≫ g)
      = f ≫ η.app X ≫ G.map g
    rw [G.map_comp, ← assoc, ← assoc]
    exact congrArg (· ≫ G.map g) (η.naturality f).symm
  natR {X Y Y'} g h := by
    show η.app X ≫ G.map (g ≫ h)
      = (η.app X ≫ G.map g) ≫ G.map h
    rw [G.map_comp, assoc]

-- 続き：adjOf の下に貼る
structure Monad (T : C ⥤ C) where
  η : Functor.idF C ⟶ T
  μ : T ⋙ T ⟶ T
  left : ∀ X, T.map (η.app X) ≫ μ.app X
    = 𝟙 (T.obj X)
  right : ∀ X, η.app (T.obj X) ≫ μ.app X
    = 𝟙 (T.obj X)
  assoc : ∀ X, T.map (μ.app X) ≫ μ.app X
    = μ.app (T.obj X) ≫ μ.app X

-- 続き：Monad の下に貼る
def monadOf (adj : F ⊣ G) : Monad (F ⋙ G) where
  η := adj.unit
  μ := whiskR (whiskL F adj.counit) G
  left X := by
    show G.map (F.map _)
      ≫ G.map (adj.counit.app _) = _
    rw [← G.map_comp, tri1, G.map_id]
  right X := tri2 adj (F.obj X)
  assoc X := by
    show G.map (F.map (G.map _)) ≫ G.map _
      = G.map _ ≫ G.map _
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map
      (adj.counit.naturality
        (adj.counit.app (F.obj X)))
end

-- 続き：monadOf の下に貼る
def flat : List (List Nat) → List Nat :=
  (monadOf freeForget).μ.app Nat

def wrap : Nat → List Nat :=
  (monadOf freeForget).η.app Nat

#eval wrap 3
#eval flat [[1, 2], [3], []]

-- 続き：wrap の下に貼る
def Counter (X : Type) : Type := Nat → X × Nat

-- いまの番号を答えにして、番号を 1 進める
def tick : Counter Nat := fun n => (n, n + 1)

-- 二段の計算をつなげて、一段にする
def join {X : Type} :
    Counter (Counter X) → Counter X :=
  (monadOf (curryAdj Nat)).μ.app X

-- 番号を二回もらって、組にする
def twoTicks : Counter (Nat × Nat) :=
  join fun n =>
    (fun m => (((tick n).1, (tick m).1), (tick m).2),
     (tick n).2)

#eval twoTicks 10

end Ken
