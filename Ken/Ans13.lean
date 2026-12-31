import Ken.Ch13

-- 『Lean 4ではじめる圏論入門』第13章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)
variable {C : Type u} [Category.{v} C]
variable {X : C} {F : C ⥤ Type v}

namespace Ans2
-- 練習 13.2 の答え
theorem eq_of_toElem (α β : homF X ⟶ F)
    (h : toElem α = toElem β) : α = β := by
  rw [← ofElem_toElem α, h, ofElem_toElem]
end Ans2

namespace Ans3
-- 練習 13.3 の答え
def secret2 (β : Type) (k : Bool → β) : Option β :=
  some (k (3 > 5))

example : secret2 Bool id = some false := by
  rfl
end Ans3

end Ken
