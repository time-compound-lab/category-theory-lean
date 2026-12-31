import Ken.Ch09

-- 『Lean 4ではじめる圏論入門』第9章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- わざと間違える
def to12 : num 3 ⟶ num 12 := ⟨⟨4, rfl⟩⟩
def to18 : num 3 ⟶ num 18 := ⟨⟨6, rfl⟩⟩

example : IsProd to12 to18 where
  pair f g := ⟨Nat.dvd_gcd f.down g.down⟩
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  uniq h k _ _ := dvd_eq h k

end Ken
