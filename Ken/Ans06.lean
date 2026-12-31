import Ken.Ch06

-- 『Lean 4ではじめる圏論入門』第6章の練習の解答（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

namespace Ans1
-- 練習 6.1 の答え
def oneLoop : Shp ⥤ Type :=
  graph Unit Unit (fun e => e) (fun e => e)
end Ans1

namespace Ans2
-- 練習 6.2 の答え
example {X Y : Shp} (f : X ⟶ Y) :
    (swapST ⋙ swapST).map f = f := by
  cases f <;> rfl
end Ans2

namespace Ans3
-- 練習 6.3 の答え
def home' : Fin 3 → Fin 2 := [0, 1, 1].get
def dest' : Fin 4 → Fin 2 := [0, 1, 1, 1].get

def moved : Tab ⥤ Type :=
  tables who home' dest' (by decide)
end Ans3

end Ken
