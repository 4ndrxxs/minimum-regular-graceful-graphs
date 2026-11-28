import Cover

namespace Graceful15.FormalSearch.BitTree

/-- Assemble the first length Boolean decisions in little-endian order. -/
def maskBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then 2^n ||| maskBits f n else maskBits f n

theorem maskBits_lt (f : Nat → Bool) (length : Nat) : maskBits f length < 2^length := by
  induction length with
  | zero => simp [maskBits]
  | succ n ih =>
    have step : 2^n < 2^(n+1) := by
      have h := Nat.two_pow_pos n
      rw [Nat.pow_succ]
      omega
    by_cases hf : f n = true
    · simpa [maskBits,hf] using Nat.or_lt_two_pow step (ih.trans step)
    · simpa [maskBits,hf] using ih.trans step

theorem maskBits_test (f : Nat → Bool) {length j : Nat} (hj : j < length) :
    (maskBits f length).testBit j = f j := by
  induction length with
  | zero => omega
  | succ n ih =>
    by_cases he : j = n
    · subst j
      have off := Nat.testBit_eq_false_of_lt (maskBits_lt f n)
      by_cases hf : f n = true <;> simp [maskBits,hf,off]
    · have lt : j < n := by omega
      have ne : n ≠ j := Ne.symm he
      by_cases hf : f n = true <;> simp [maskBits,hf,ne,ih lt]

theorem fits_some_prefix {n m k : Nat} (s : Realization n m k) (hm : 0<m) (fixed : Nat) :
    ∃ c : Fin (4^fixed), Fits s (prefixPins m fixed c.val) := by
  let status : Nat → Bool := fun j =>
    if j%2=0 then decide (mark m (j/2+1) ∈ s.marks)
    else decide (mark m (m-(j/2+1)) ∈ s.marks)
  let code := maskBits status (2*fixed)
  have hpow : (2:Nat)^(2*fixed) = 4^fixed := by rw [Nat.pow_mul]
  have bound : code < 4^fixed := hpow ▸ maskBits_lt status (2*fixed)
  refine ⟨⟨code,bound⟩,?_⟩
  intro x b hx
  obtain ⟨lo,hi⟩ := endpoints_of_positive_span s hm
  rcases List.mem_append.mp hx with hends | hinside
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hends
    rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact iff_of_true rfl lo
    · exact iff_of_true rfl hi
  · obtain ⟨i,hir,here⟩ := List.mem_flatMap.mp hinside
    have ilt := List.mem_range.mp hir
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at here
    rcases here with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have he : (2*i)%2=0 := by omega
      have hd : (2*i)/2=i := by omega
      change code.testBit (2*i) = true ↔ _
      rw [show code.testBit (2*i) = status (2*i) from maskBits_test status (by omega)]
      simp [status,he,hd]
    · have hd : (2*i+1)/2=i := by omega
      change code.testBit (2*i+1) = true ↔ _
      rw [show code.testBit (2*i+1) = status (2*i+1) from maskBits_test status (by omega)]
      simp [status,hd]

theorem no_realization_of_full_cover {n m k fixed : Nat} (hm : 0<m)
    (cover : PrefixCover n m k fixed) (hfull : cover.mask = 2^(4^fixed)-1) :
    ¬ Nonempty (Realization n m k) := by
  rintro ⟨s⟩
  obtain ⟨c,here⟩ := fits_some_prefix s hm fixed
  have bit : cover.mask.testBit c.val = true := by
    simp [hfull,Nat.testBit_two_pow_sub_one,c.isLt]
  exact cover.excludes c bit s here

#print axioms no_realization_of_full_cover

end Graceful15.FormalSearch.BitTree
