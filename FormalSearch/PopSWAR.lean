import FastCount
import Mathlib.Tactic.Ring

/-! A population count with three layers of parallel additions on a natural number.
Each layer adds adjacent lanes. A single remainder sums the resulting bytes. -/

namespace Graceful15.FormalSearch.BitTree.SWAR

set_option maxRecDepth 8192

def pack (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + 2^w * pack w n (fun i => f (i+1))

def mask (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^w - 1 + 2^(2*w) * mask w n

def layer (w n x : Nat) : Nat :=
  (x &&& mask w n) + ((x >>> w) &&& mask w n)

private theorem mask_low (w n : Nat) : mask w (n+1) % 2^(2*w) = 2^w-1 := by
  have small : 2^w-1 < 2^(2*w) := by
    have hp := Nat.two_pow_pos w
    have hm : (2:Nat)^w ≤ 2^(2*w) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  simp [mask, Nat.mod_eq_of_lt small]

private theorem mask_high (w n : Nat) : mask w (n+1) >>> (2*w) = mask w n := by
  have small : 2^w-1 < 2^(2*w) := by
    have hp := Nat.two_pow_pos w
    have hm : (2:Nat)^w ≤ 2^(2*w) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [mask, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt small, Nat.zero_add]

private theorem and_split (w n x : Nat) :
    (x &&& mask w (n+1)) = x % 2^w + 2^(2*w) * ((x >>> (2*w)) &&& mask w n) := by
  have low : (x &&& mask w (n+1)) % 2^(2*w) = x % 2^w := by
    rw [Nat.and_mod_two_pow, mask_low, Nat.and_two_pow_sub_one_eq_mod]
    rw [show 2*w = w+w by omega, Nat.pow_add, Nat.mod_mul_right_mod]
  have high : (x &&& mask w (n+1)) >>> (2*w) = (x >>> (2*w)) &&& mask w n := by
    rw [Nat.shiftRight_and_distrib, mask_high]
  have split := Nat.mod_add_div (x &&& mask w (n+1)) (2^(2*w))
  rw [← Nat.shiftRight_eq_div_pow, low, high] at split
  exact split.symm

private theorem layer_split (w n x : Nat) :
    layer w (n+1) x = (x % 2^w + (x >>> w) % 2^w) +
      2^(2*w) * layer w n (x >>> (2*w)) := by
  unfold layer
  rw [and_split, and_split]
  rw [← Nat.shiftRight_add, Nat.add_comm w (2*w), Nat.shiftRight_add]
  ring

private theorem pack_low (w n : Nat) (f : Nat → Nat) (hf : f 0 < 2^w) :
    pack w (n+1) f % 2^w = f 0 := by simp [pack, Nat.mod_eq_of_lt hf]

private theorem pack_high (w n : Nat) (f : Nat → Nat) (hf : f 0 < 2^w) :
    pack w (n+1) f >>> w = pack w n (fun i => f (i+1)) := by
  rw [pack, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hf, Nat.zero_add]

theorem layer_pack (w n : Nat) (f : Nat → Nat) (hf : ∀ i, f i < 2^w) :
    layer w n (pack w (2*n) f) =
      pack (2*w) n (fun i => f (2*i) + f (2*i+1)) := by
  induction n generalizing f with
  | zero => simp [layer, mask, pack]
  | succ n ih =>
    rw [layer_split, show 2*(n+1) = (2*n+1)+1 by omega]
    rw [pack_low _ _ _ (hf 0), pack_high _ _ _ (hf 0),
      pack_low _ _ _ (hf 1)]
    rw [show 2*w = w+w by omega, Nat.shiftRight_add, pack_high _ _ _ (hf 0),
      pack_high _ _ _ (hf 1), ← two_mul w]
    rw [ih _ (fun i => hf ((i+1)+1)), pack]
    rfl

private theorem bitSum_le (w x : Nat) : bitSum w x ≤ w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [bitSum]
    split <;> omega

private theorem bitSum_one (x : Nat) : bitSum 1 x = x % 2 := by
  simp only [bitSum, Nat.zero_add]
  by_cases h : x.testBit 0 = true
  · simp [h, (Nat.mod_two_eq_one_iff_testBit_zero).2 h]
  · have hn : x % 2 ≠ 1 := fun hc => h ((Nat.mod_two_eq_one_iff_testBit_zero).1 hc)
    have r := Nat.mod_lt x (by decide : 0 < 2)
    simp [h, show x%2=0 by omega]

private theorem pack_bits (n x : Nat) :
    pack 1 n (fun i => bitSum 1 (x >>> i)) = x % 2^n := by
  induction n generalizing x with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack]
    simp only [Nat.shiftRight_zero, bitSum_one]
    have tail : pack 1 n (fun i => (x >>> (i+1)) % 2) = (x >>> 1) % 2^n := by
      simpa only [bitSum_one, ← Nat.shiftRight_add, Nat.add_comm 1] using ih (x >>> 1)
    rw [tail, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [Nat.pow_succ, Nat.mul_comm (2^n) 2]
    have h := Nat.mod_add_div (x % (2 * 2^n)) 2
    rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h

def reduce : (r n x : Nat) → Nat
  | 0, n, x => x % 2^n
  | r+1, n, x => layer (2^r) n (reduce r (2*n) x)

private theorem bitSum_pair (w i x : Nat) :
    bitSum w (x >>> (w*(2*i))) + bitSum w (x >>> (w*(2*i+1))) =
      bitSum (2*w) (x >>> ((2*w)*i)) := by
  rw [show 2*w = w+w by omega, bitSum_add, ← Nat.shiftRight_add]
  rw [show w*(2*i) = (w+w)*i by ring, show w*(2*i+1) = (w+w)*i+w by ring]

theorem reduce_eq (r n x : Nat) :
    reduce r n x = pack (2^r) n (fun i => bitSum (2^r) (x >>> ((2^r)*i))) := by
  induction r generalizing n with
  | zero => simpa [reduce] using (pack_bits n x).symm
  | succ r ih =>
    rw [reduce, ih, layer_pack]
    · rw [Nat.pow_succ, Nat.mul_comm (2^r) 2]
      apply congrArg (pack (2*2^r) n)
      funext i
      exact bitSum_pair _ _ _
    · intro i
      exact lt_of_le_of_lt (bitSum_le _ _) (Nat.lt_two_pow_self)


private theorem mod_scale_byte (a b : Nat) : (a + 2^8*b) % 255 = (a+b)%255 := by
  change (a+256*b)%255 = (a+b)%255
  rw [show a+256*b=(a+b)+255*b by omega, Nat.add_mul_mod_self_left]

private theorem counts_mod (n x : Nat) :
    pack 8 n (fun i => bitSum 8 (x >>> (8*i))) % 255 = bitSum (8*n) x % 255 := by
  induction n generalizing x with
  | zero => simp [pack, bitSum]
  | succ n ih =>
    rw [pack, mod_scale_byte, ← Nat.add_mod_mod]
    have tail : (fun i => bitSum 8 (x >>> (8*(i+1)))) =
        (fun i => bitSum 8 ((x >>> 8) >>> (8*i))) := by
      funext i
      rw [← Nat.shiftRight_add, show 8*(i+1) = 8+8*i by omega]
    rw [tail, ih, Nat.add_mod_mod, Nat.mul_succ, Nat.add_comm (8*n) 8, bitSum_add]
    simp only [Nat.mul_zero, Nat.shiftRight_zero]

/-- The base 256 digits of the third layer are byte counts.
Since 256 is 1 modulo 255 and the entire count is less than 255,
one remainder sums all the digits without an intermediate multiplication. -/
theorem three_layers (n x : Nat) (h : 8*n < 255) :
    reduce 3 n x % 255 = popBytes n x := by
  rw [reduce_eq]
  change pack 8 n (fun i => bitSum 8 (x >>> (8*i))) % 255 = _
  rw [counts_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt (bitSum_le _ _) h), popBytes_eq]

private def addLanes (s m x : Nat) : Nat := (x &&& m) + ((x >>> s) &&& m)

/-- Count the low 152 bits with three layers of masked additions. -/
def fast152 (x : Nat) : Nat :=
  let a := addLanes 1 0x55555555555555555555555555555555555555 (x%5708990770823839524233143877797980545530986496)
  let b := addLanes 2 0x33333333333333333333333333333333333333 a
  addLanes 4 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f b % 255

theorem fast152_eq (x : Nat) : fast152 x = popBytes 19 x := by
  have e : fast152 x = reduce 3 19 x % 255 := by rfl
  exact e.trans (three_layers 19 x (by decide))

#print axioms fast152_eq

/-- Count the low 168 bits with three layers of masked additions. -/
def fast168 (x : Nat) : Nat :=
  let a := addLanes 1 0x555555555555555555555555555555555555555555 (x%374144419156711147060143317175368453031918731001856)
  let b := addLanes 2 0x333333333333333333333333333333333333333333 a
  addLanes 4 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f b % 255

theorem fast168_eq (x : Nat) : fast168 x = popBytes 21 x := by
  have e : fast168 x = reduce 3 21 x % 255 := by rfl
  exact e.trans (three_layers 21 x (by decide))

#print axioms fast168_eq

end Graceful15.FormalSearch.BitTree.SWAR
