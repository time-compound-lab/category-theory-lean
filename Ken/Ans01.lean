import Ken.Ch01

-- 『Lean 4ではじめる圏論入門』第1章の練習の解答（本の原稿から書き出したもの）
namespace Ch01

namespace Ans1
-- 練習 1.1 の答え
example : twice ≫ twice ≫ shout
    = shout ∘ twice ∘ twice := rfl
end Ans1

namespace Ans2
-- 練習 1.2 の答え
theorem same_unique {A : Type} (e : A → A)
    (he : ∀ f : A → A, e ≫ f = f) : e = same A := by
  rw [← seq_same e]
  exact he (same A)
end Ans2

end Ch01
