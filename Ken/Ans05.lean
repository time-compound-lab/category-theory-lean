import Ken.Ch05

-- 『Lean 4ではじめる圏論入門』第5章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Ans1
-- 練習 5.1 の答え
def optF : Type ⥤ Type where
  obj X := Option X
  map f := Option.map f
  map_id X := by
    funext o
    cases o <;> rfl
  map_comp f g := by
    funext o
    cases o <;> rfl
end Ans1

namespace Ans2
-- 練習 5.2 の答え
def sub3 : LeCat ⥤ LeCat where
  obj n := Nat.sub n 3
  map f := ⟨Nat.sub_le_sub_right f.down 3⟩
  map_id _ := rfl
  map_comp _ _ := rfl
end Ans2

end Ken
