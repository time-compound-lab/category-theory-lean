-- 『Lean 4ではじめる圏論入門』第1章（本の原稿から書き出したもの）
namespace Ch01

-- 新しい画面
def twice (n : Nat) : Nat := 2 * n

def shout (n : Nat) : String := s!"{n}!"

#eval twice 21
#eval shout 3
#check twice

-- 続き：shout の下に貼る
def seq {A B C : Type}
    (f : A → B) (g : B → C) : A → C :=
  fun x => g (f x)

infixr:80 " ≫ " => seq

#eval (twice ≫ shout) 3
#check twice ≫ shout

-- 続き：seq の下に貼る
example : twice ≫ shout = shout ∘ twice := rfl

-- 続き：seq の下に貼る
def same (A : Type) : A → A := fun x => x

theorem seq_assoc {A B C D : Type}
    (f : A → B) (g : B → C) (h : C → D) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) := rfl

theorem same_seq {A B : Type} (f : A → B) :
    same A ≫ f = f := rfl

theorem seq_same {A B : Type} (f : A → B) :
    f ≫ same B = f := rfl

-- 続き：seq_same の下に貼る
theorem same_way {A B : Type}
    (f : A → B) (g : B → A) (h : A → B)
    (hfg : f ≫ g = same A) (hgh : g ≫ h = same B) :
    f = h := by -- ①
  rw [← seq_same f] -- ②
  rw [← hgh] -- ③
  rw [← seq_assoc] -- ④
  rw [hfg] -- ⑤
  rw [same_seq]

namespace Try1
-- 試す
example {A B : Type}
    (f : A → B) (g : B → A) (h : A → B)
    (hfg : f ≫ g = same A) (hgh : g ≫ h = same B) :
    f = h := by
  rw [← seq_same f, ← hgh, ← seq_assoc, hfg, same_seq]
end Try1

end Ch01
