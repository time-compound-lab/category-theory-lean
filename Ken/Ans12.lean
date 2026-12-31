import Ken.Ch12

-- 『Lean 4ではじめる圏論入門』第12章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Ans1
-- 練習 12.1 の答え
def pairF : Type ⥤ Type where
  obj Y := Y × Y
  map g := fun p => (g p.1, g p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def pairRep : homF Bool ≅ pairF :=
  isoOfApp
    (fun _ =>
      { hom := fun f => (f true, f false)
        inv := fun p => fun b => cond b p.1 p.2
        hom_inv := by
          funext f
          funext b
          cases b <;> rfl
        inv_hom := rfl })
    (fun _ => rfl)
end Ans1

namespace Ans2
-- 練習 12.2 の答え
example {C : Type u} [Category.{v} C] {X Y : C}
    (f : X ⟶ Y) : (homF X).map (𝟙 Y) f = f := by
  exact congrFun ((homF X).map_id Y) f
end Ans2

end Ken
