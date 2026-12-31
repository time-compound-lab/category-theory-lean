import Ken.Ch02

-- 『Lean 4ではじめる圏論入門』第3章　わざと間違える（本の原稿から書き出したもの）
namespace Ch02
open Category (id_comp comp_id assoc)

-- わざと間違える
instance : Category Type where
  Hom A B := A → B
  id A := fun x => x
  comp f g := fun x => g (f x)
  id_comp f := rfl
  comp_id f := rfl
  assoc f g h := rfl

end Ch02
