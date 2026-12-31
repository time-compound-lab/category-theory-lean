import Ken.Ch09

-- 『Lean 4ではじめる圏論入門』第9章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Ans1
-- 練習 9.1 の答え
def minC (a b : LeCat) : LeCat := Nat.min a b

def minL (a b : LeCat) : minC a b ⟶ a :=
  ⟨Nat.min_le_left a b⟩
def minR (a b : LeCat) : minC a b ⟶ b :=
  ⟨Nat.min_le_right a b⟩

def minProd (a b : LeCat) :
    IsProd (minL a b) (minR a b) where
  pair f g := ⟨Nat.le_min.mpr ⟨f.down, g.down⟩⟩
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  uniq h k _ _ := le_eq h k
end Ans1

namespace Ans2
-- 練習 9.2 の答え
def terminalUnique {C : Type u} [Category.{v} C]
    {S T : C} (hS : IsTerminal S)
    (hT : IsTerminal T) : S ≅ T where
  hom := hT.to S
  inv := hS.to T
  hom_inv := hS.uniq _ _
  inv_hom := hT.uniq _ _
end Ans2

namespace Ans3
-- 練習 9.3 の答え
def prodSwap {C : Type u} [Category.{v} C]
    {A B P : C} {p : P ⟶ A} {q : P ⟶ B}
    (h : IsProd p q) : IsProd q p where
  pair f g := h.pair g f
  pair_fst f g := h.pair_snd g f
  pair_snd f g := h.pair_fst g f
  uniq m n e1 e2 := h.uniq m n e2 e1
end Ans3

end Ken
