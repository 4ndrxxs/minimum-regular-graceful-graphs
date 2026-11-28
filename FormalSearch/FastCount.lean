import BitTree

namespace Graceful15.FormalSearch.BitTree

def bitSum : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, x => bitSum w x + if x.testBit w then 1 else 0

theorem bitSum_add (a b x : Nat) :
    bitSum (a+b) x = bitSum a x + bitSum b (x >>> a) := by
  induction b with
  | zero => simp [bitSum]
  | succ b ih => simp [bitSum,ih,Nat.testBit_shiftRight,Nat.add_assoc]

theorem bitSum_mod {i k : Nat} (hi : i ≤ k) (x : Nat) :
    bitSum i (x % 2^k) = bitSum i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have lt : i < k := by omega
    simp [bitSum,ih (by omega),Nat.testBit_mod_two_pow,lt]

theorem bitSum_card (w x : Nat) :
    bitSum w x = ((Finset.range w).filter fun i => x.testBit i = true).card := by
  induction w with
  | zero => simp [bitSum]
  | succ w ih =>
    have hnew : w ∉ (Finset.range w).filter (fun i => x.testBit i = true) := by simp
    by_cases hbit : x.testBit w = true <;>
      simp [bitSum, ih, Finset.range_add_one, Finset.filter_insert, hbit, hnew]

/-- Nibble number i of the literal holds the population count of byte i. -/
def byteCount (x : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(x%256))) % 16

private theorem byteTable : ∀ x : Fin 256, byteCount x.val = bitSum 8 x.val := by decide +kernel

theorem byteCount_eq (x : Nat) : byteCount x = bitSum 8 x := by
  have ht := byteTable ⟨x%256, Nat.mod_lt _ (by decide)⟩
  have hm := bitSum_mod (le_refl 8) x
  change bitSum 8 (x%256) = _ at hm
  calc
    _ = byteCount (x%256) := by simp [byteCount]
    _ = _ := ht.trans hm

def popBytes : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => byteCount x + popBytes n (x >>> 8)

theorem popBytes_eq (n x : Nat) : popBytes n x = bitSum (8*n) x := by
  induction n generalizing x with
  | zero => simp [popBytes,bitSum]
  | succ n ih =>
    rw [popBytes, byteCount_eq,ih,Nat.mul_succ,Nat.add_comm (8*n) 8,bitSum_add]

/-- A lower bound on the number of missing positive distances in the partial marks. -/
def deficit (m : Nat) (q : State) := m - popBytes ((m+7)/8) (q.gaps >>> 1)

theorem deficit_le_missing {n m k} {s : Realization n m k} {q a} (h : Agrees s q a) :
    deficit m q ≤ (missing a).card := by
  let seen := (Finset.univ : Finset (Fin m)) \ missing a
  have cover (d : Fin m) (hd : d ∈ seen) : q.gaps.testBit (d.val+1) = true := by
    have hn := (Finset.mem_sdiff.mp hd).2
    have ex : ∃ i ∈ a, ∃ j ∈ a, Nat.dist i.val j.val = d.val+1 := by
      by_contra hh
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    obtain ⟨i,hi,j,hj,he⟩ := ex
    rw [← he]
    exact h.gaps _ hi _ hj
  have bound : seen.card ≤ bitSum (8*((m+7)/8)) (q.gaps >>> 1) := by
    rw [bitSum_card]
    apply Finset.card_le_card_of_injOn Fin.val
    · intro d hd
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by have := d.isLt; omega),
        by simpa only [Nat.testBit_shiftRight,Nat.add_comm 1 d.val] using cover d hd⟩
    · exact Fin.val_injective.injOn
  have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (missing a))
  change seen.card + (missing a).card = _ at hpart
  simp only [Finset.card_univ,Fintype.card_fin] at hpart
  dsimp only [deficit]
  rw [popBytes_eq]
  omega

end Graceful15.FormalSearch.BitTree
