import Ken.Ch10

-- 『Lean 4ではじめる圏論入門』第10章　わざと間違える（本の原稿から書き出したもの）
namespace Ken

universe v u v₁ u₁ v₂ u₂ v₃ u₃
open Category (id_comp comp_id assoc)

-- わざと間違える
example (k : Nat) : mulF k ⊣ divF k where
  equiv _ _ :=
    { to := fun h =>
        ⟨(Nat.le_div_iff_mul_le (by omega)).mpr
          h.down⟩
      back := fun h =>
        ⟨(Nat.le_div_iff_mul_le (by omega)).mp
          h.down⟩
      back_to := fun _ => rfl
      to_back := fun _ => rfl }
  natL _ _ := rfl
  natR _ _ := rfl

end Ken
