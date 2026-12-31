import Ken.Ch05

-- 『Lean 4ではじめる圏論入門』第6章（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- 続き：ask の下に貼る
inductive Shp
  | edge | vert

inductive ShpHom : Shp → Shp → Type
  | idE : ShpHom .edge .edge
  | idV : ShpHom .vert .vert
  | src : ShpHom .edge .vert
  | tgt : ShpHom .edge .vert

instance : Category Shp where
  Hom := ShpHom
  id
    | .edge => .idE
    | .vert => .idV
  comp
    | .idE, g => g
    | .idV, g => g
    | .src, .idV => .src
    | .tgt, .idV => .tgt
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by
    cases f <;> cases g <;> cases h <;> rfl

-- 続き：ShpHom の下に貼る
def graph (V E : Type) (s t : E → V) :
    Shp ⥤ Type where
  obj
    | .edge => E
    | .vert => V
  map
    | .idE => fun e => e
    | .idV => fun v => v
    | .src => s
    | .tgt => t
  map_id X := by cases X <;> rfl
  map_comp f g := by cases f <;> cases g <;> rfl

-- 続き：graph の下に貼る
def g7 : Shp ⥤ Type :=
  graph (Fin 5) (Fin 7)
    (fun e => [0, 1, 2, 2, 3, 4, 1].get e)
    (fun e => [1, 2, 0, 3, 4, 3, 1].get e)

#eval (List.finRange 7).map fun e =>
  (g7.map ShpHom.src e, g7.map ShpHom.tgt e)

-- 続き：g7 の下に貼る
def swapST : Shp ⥤ Shp where
  obj X := X
  map
    | .idE => .idE
    | .idV => .idV
    | .src => .tgt
    | .tgt => .src
  map_id X := by cases X <;> rfl
  map_comp f g := by cases f <;> cases g <;> rfl

#eval (List.finRange 7).map fun e =>
  ((swapST ⋙ g7).map ShpHom.src e,
   (swapST ⋙ g7).map ShpHom.tgt e)

-- 続き：swapST の下に貼る
inductive Tab
  | order | cust | area

inductive TabHom : Tab → Tab → Type
  | self (T : Tab) : TabHom T T
  | who : TabHom .order .cust
  | home : TabHom .cust .area
  | dest : TabHom .order .area

instance : Category Tab where
  Hom := TabHom
  id T := .self T
  comp
    | .self _, g => g
    | .who, .self _ => .who
    | .home, .self _ => .home
    | .dest, .self _ => .dest
    | .who, .home => .dest
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by
    cases f <;> cases g <;> cases h <;> rfl

-- 続き：TabHom の下に貼る
def tables {O K A : Type} (who : O → K)
    (home : K → A) (dest : O → A)
    (h : ∀ o, dest o = home (who o)) :
    Tab ⥤ Type where
  obj
    | .order => O
    | .cust => K
    | .area => A
  map
    | .self _ => fun x => x
    | .who => who
    | .home => home
    | .dest => dest
  map_id _ := rfl
  map_comp f g := by
    cases f <;> cases g <;>
      first | rfl | exact funext h

-- 続き：tables の下に貼る
def who : Fin 4 → Fin 3 := [0, 1, 1, 2].get
def home : Fin 3 → Fin 2 := [0, 1, 0].get
def dest : Fin 4 → Fin 2 := [0, 1, 1, 0].get

def shop : Tab ⥤ Type :=
  tables who home dest (by decide)

end Ken
