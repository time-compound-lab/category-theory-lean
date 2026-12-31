import Ken.Ch04

-- 『Lean 4ではじめる圏論入門』第4章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Ans1
-- 練習 4.1 の答え
def reIso :
    (Nat × (Nat × Bool)) ≅ ((Nat × Nat) × Bool) where
  hom := fun p => ((p.1, p.2.1), p.2.2)
  inv := fun q => (q.1.1, (q.1.2, q.2))
  hom_inv := by rfl
  inv_hom := by rfl
end Ans1

namespace Ans2
-- 練習 4.2 の答え
theorem epi_of_iso {C : Type u} [Category.{v} C]
    {X Y : C} (i : X ≅ Y) : Epi i.hom := by
  intro Z g h e
  rw [← id_comp g, ← i.inv_hom, assoc, e, ← assoc,
    i.inv_hom, id_comp]
end Ans2

namespace Ans3
-- 練習 4.3 の答え
theorem mono_of_inj {X Y : Type} (f : X ⟶ Y)
    (hf : ∀ a b, f a = f b → a = b) : Mono f := by
  intro Z g h e
  funext z
  exact hf (g z) (h z) (congrFun e z)
end Ans3

end Ken
