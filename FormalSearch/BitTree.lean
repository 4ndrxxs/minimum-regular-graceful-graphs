import Model
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Fin

namespace Graceful15.FormalSearch.BitTree

structure State where
  yes : Nat
  rev : Nat
  gaps : Nat
  allowed : Nat
  count : Nat
  deriving Inhabited

def initial (m : Nat) : State := ⟨0,0,1,2^(m+1)-1,0⟩

def add {m : Nat} (q : State) (x : Mark m) : State :=
  if q.yes.testBit x.val then q else
    ⟨q.yes ||| 2^x.val, q.rev ||| 2^(m-x.val),
      q.gaps ||| (q.yes >>> x.val) ||| (q.rev >>> (m-x.val)), q.allowed, q.count+1⟩

def ban {m : Nat} (q : State) (x : Mark m) : State :=
  {q with allowed := q.allowed ^^^ (q.allowed &&& 2^x.val)}

structure Agrees {n m k} (s : Realization n m k) (q : State) (a : Finset (Mark m)) : Prop where
  sub : a ⊆ s.marks
  card : q.count = a.card
  yes : ∀ x : Mark m, q.yes.testBit x.val = true ↔ x ∈ a
  rev : ∀ x ∈ a, q.rev.testBit (m-x.val) = true
  zero : q.gaps.testBit 0 = true
  gaps : ∀ x ∈ a, ∀ y ∈ a, q.gaps.testBit (Nat.dist x.val y.val) = true
  allowed : ∀ x ∈ s.marks, q.allowed.testBit x.val = true

theorem agrees_initial {n m k} (s : Realization n m k) : Agrees s (initial m) ∅ := by
  refine ⟨by simp, rfl, ?_, by simp, ?_, by simp, ?_⟩
  · intro x; simp [initial]
  · change (1 : Nat).testBit 0 = true
    decide
  · intro x _; simp [initial, Nat.testBit_two_pow_sub_one, x.isLt]

theorem agrees_ban {n m k} {s : Realization n m k} {q a} (h : Agrees s q a)
    {p : Mark m} (hp : p ∉ s.marks) : Agrees s (ban q p) a := by
  refine ⟨h.sub,h.card,h.yes,h.rev,h.zero,h.gaps,?_⟩
  intro x hx
  have hn : p.val ≠ x.val := fun he => hp (Fin.ext he ▸ hx)
  simp [ban,hn,h.allowed x hx]

theorem agrees_add {n m k} {s : Realization n m k} {q a} (h : Agrees s q a)
    {p : Mark m} (hp : p ∈ s.marks) : Agrees s (add q p) (insert p a) := by
  by_cases hx : q.yes.testBit p.val = true
  · simpa [add,hx,Finset.insert_eq_of_mem ((h.yes p).1 hx)] using h
  have hn : p ∉ a := fun hh => hx ((h.yes p).2 hh)
  have cross (x : Mark m) (hh : x ∈ a) :
      ((q.yes >>> p.val) ||| (q.rev >>> (m-p.val))).testBit (Nat.dist p.val x.val) = true := by
    simp only [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
    rcases le_total p.val x.val with le | le
    · rw [Nat.dist_eq_sub_of_le le]
      exact Or.inl (by simpa [Nat.add_sub_of_le le] using (h.yes x).2 hh)
    · rw [Nat.dist_eq_sub_of_le_right le]
      have hidx : m-p.val+(p.val-x.val)=m-x.val := by have := p.isLt; omega
      exact Or.inr (hidx ▸ h.rev x hh)
  simp only [add,hx,Bool.false_eq_true,↓reduceIte]
  refine ⟨Finset.insert_subset hp h.sub, by simp [h.card,hn], ?_, ?_,
    by
      simp only [Nat.testBit_or,Bool.or_eq_true]
      exact Or.inl (Or.inl h.zero), ?_, h.allowed⟩
  · intro x
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      Finset.mem_insert, h.yes]
    exact ⟨fun hh => hh.elim Or.inr (fun he => Or.inl (Fin.ext he.symm)),
      fun hh => hh.elim (fun he => Or.inr (congrArg Fin.val he.symm)) Or.inl⟩
  · intro x hmem
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    rcases Finset.mem_insert.mp hmem with rfl | hh
    · exact Or.inr rfl
    · exact Or.inl (h.rev _ hh)
  · intro x hxm y hym
    rw [Nat.or_assoc, Nat.testBit_or, Bool.or_eq_true]
    rcases Finset.mem_insert.mp hxm with rfl | hxx <;> rcases Finset.mem_insert.mp hym with rfl | hyy
    · exact Or.inl (by simp [h.zero])
    · exact Or.inr (cross _ hyy)
    · exact Or.inr (by rw [Nat.dist_comm x.val y.val]; exact cross _ hxx)
    · exact Or.inl (h.gaps _ hxx _ hyy)

end Graceful15.FormalSearch.BitTree
