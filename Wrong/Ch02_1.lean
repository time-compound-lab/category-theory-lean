import Ken.Ch02

-- 『Lean 4ではじめる圏論入門』第2章　わざと間違える（本の原稿から書き出したもの）
namespace Ch02
open Category (id_comp comp_id assoc)

-- わざと間違える
instance : Category Te where
  Hom _ _ := Te
  id _ := .nashi
  comp := win
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by
    cases f <;> cases g <;> cases h <;> rfl

end Ch02
