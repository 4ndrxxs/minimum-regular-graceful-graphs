import BatchResult
import Reflection

namespace Graceful15.FormalSearch.BitTree

structure PrefixCover (n m k fixed : Nat) where
  mask : Nat
  excludes : ∀ (code : Fin (4^fixed)), mask.testBit code.val = true →
    ∀ s : Realization n m k, ¬ Fits s (prefixPins m fixed code.val)

def prefixMask {n m k fixed} : List (ProvedPrefix n m k fixed) → Nat
  | [] => 0
  | x::xs => (2^x.code.val) ||| prefixMask xs

theorem prefixMask_excludes {n m k fixed} (xs : List (ProvedPrefix n m k fixed))
    (c : Fin (4^fixed)) (h : (prefixMask xs).testBit c.val = true)
    (s : Realization n m k) : ¬ Fits s (prefixPins m fixed c.val) := by
  induction xs with
  | nil => simp [prefixMask] at h
  | cons x xs ih =>
    simp only [prefixMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · exact (congrArg (fun v => ¬ Fits s (prefixPins m fixed v)) h) ▸ x.excludes s
    · exact ih h

def PrefixCover.ofList {n m k fixed} (xs : List (ProvedPrefix n m k fixed)) (mask : Nat)
    (h : prefixMask xs = mask) : PrefixCover n m k fixed :=
  ⟨mask,fun c hb s => prefixMask_excludes xs c (h ▸ hb) s⟩

def PrefixCover.union {n m k fixed} (a b : PrefixCover n m k fixed) : PrefixCover n m k fixed :=
  ⟨a.mask ||| b.mask,fun c hb s => by
    rw [Nat.testBit_or,Bool.or_eq_true] at hb
    exact hb.elim (fun h => a.excludes c h s) (fun h => b.excludes c h s)⟩

def coverageCount (cover : PrefixCover 20 150 15 6) : Nat :=
  ((Finset.range 4096).filter fun i => cover.mask.testBit i = true).card

theorem coverageCount_eq (cover : PrefixCover 20 150 15 6) :
    coverageCount cover = popBytes 512 cover.mask := by
  rw [popBytes_eq,bitSum_card]
  rfl

def firstMask : Nat := 0xfffffbffffdffdbffbdfb197d917953ffbdfb197d917953f9117155713371ffffbdfb197d917953f911711171117153f911711171117153f9117155713371ffffbdfb197d917953f911711171117153f911711171117153f9117155713371ffff99791179117153f911715171157557f911713171137373f111f1f5f13fffffffffff997f997953ff99791179117153ff99791179117153f9117155713371ffff99791179117153f911711171117153f911711171117153f1117155713371ffff99791179117153f911711171117153f911711171117153f1117155713371fff911711171117153f111715171157557f111713171137373f111f1f5f13fffffffffff997f997953ff99791179117153ff99791179117153f9117155713371ffff99791179117153f911711171117153f911711171117153f1117155713371ffff99791179117153f911711171117153f911711171117153f1117155713371fff911711171117153f111715171157557f111713171137373f111f1f5f13fffffff99791179117153f911711171117153f911711171117153f1117155713371fff911711171117153f111715171517153f111711571157157f1117555757775fff911711171117153f111713171317173f111711371137153f1117377733373fff1117111f111f153f11171f1f1f5f5f7f111713ff11ff37ff111fffffffffffff

private theorem first_blocks : ∀ b : Fin 64, (firstMask >>> (64*b.val)) % (2^64) = Batch.masks.getD b.val 0 := by
  decide +kernel

def initialCover : PrefixCover 20 150 15 6 :=
  ⟨firstMask,fun c hc s => by
    apply Batch.excludes c _ s
    have hdiv : c.val / 64 < 64 := by have h := c.isLt; change c.val < 4096 at h; omega
    have hr := Nat.mod_lt c.val (by decide : 0 < 64)
    have hbit := congrArg (fun a : Nat => a.testBit (c.val % 64)) (first_blocks ⟨c.val/64,hdiv⟩)
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hr,decide_true,Bool.true_and,Nat.div_add_mod] at hbit
    exact hbit.symm.trans hc⟩

end Graceful15.FormalSearch.BitTree
