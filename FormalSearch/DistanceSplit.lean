import PrefixBatch
import PopSWAR

namespace Graceful15.FormalSearch.BitTree

/-- Every set bit participates, or the checker conservatively runs out of fuel. -/
def allBits : Nat → Nat → (Nat → Bool) → Bool
  | 0, bits, _ => bits == 0
  | fuel+1, bits, f => if bits = 0 then true else
      f bits.log2 && allBits fuel (bits ^^^ 2^bits.log2) f

theorem allBits_false {bits pos : Nat} {f : Nat → Bool}
    (hp : bits.testBit pos = true) (hf : f pos = false) (fuel : Nat) :
    allBits fuel bits f = false := by
  induction fuel generalizing bits with
  | zero =>
    have hn : bits ≠ 0 := by intro he; simp [he] at hp
    simpa [allBits] using hn
  | succ fuel ih =>
    have hn : bits ≠ 0 := by intro he; simp [he] at hp
    by_cases he : bits.log2 = pos
    · simp [allBits,hn,he,hf]
    · have hp' : (bits ^^^ 2^bits.log2).testBit pos = true := by
        simp [Nat.testBit_xor,he,hp]
      simp [allBits,hn,ih hp']

def starts (q : State) (d : Nat) := q.allowed &&& (q.allowed >>> d)

theorem selected_start {n m k} {s : Realization n m k} {q a}
    (h : Agrees s q a) (i : Fin m) :
    (starts q (i.val+1)).testBit (s.edge i).1.val = true ∧
    (s.edge i).1.val + (i.val+1) = (s.edge i).2.val := by
  obtain ⟨ha,hb⟩ := s.endpoints i
  have hd := s.weight i
  rw [Nat.dist_eq_sub_of_le (s.ordered i).le] at hd
  have lo : (s.edge i).1.val < (s.edge i).2.val := s.ordered i
  have eq : i.val+1 + (s.edge i).1.val = (s.edge i).2.val := by omega
  exact ⟨by simp [starts,Nat.testBit_shiftRight,eq,h.allowed _ ha,h.allowed _ hb],by omega⟩

def addPair (m : Nat) (q : State) (d p : Nat) : State :=
  add (add q (mark m p)) (mark m (p+d))

theorem agrees_selected_pair {n m k} {s : Realization n m k} {q a}
    (h : Agrees s q a) (i : Fin m) :
    ∃ b, Agrees s (addPair m q (i.val+1) (s.edge i).1.val) b := by
  have he := (selected_start h i).2
  have ident (x : Mark m) : mark m x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  refine ⟨insert (s.edge i).2 (insert (s.edge i).1 a),?_⟩
  simp only [addPair,he,ident]
  exact agrees_add (agrees_add h (s.endpoints i).1) (s.endpoints i).2

/-- Keep each mathematically possible lower endpoint of difference i+1. -/
def splitDistance {m : Nat} (q : State) (i : Fin m) (f : Nat → State → Bool) : Bool :=
  allBits (m+1) (starts q (i.val+1))
    (fun p => f p (addPair m q (i.val+1) p))

theorem splitDistance_sound {n m k} {s : Realization n m k} {q a}
    (h : Agrees s q a) (i : Fin m) (f : Nat → State → Bool)
    (hf : ∀ p q' a', Agrees s q' a' → f p q' = false) :
    splitDistance q i f = false := by
  obtain ⟨b,hb⟩ := agrees_selected_pair h i
  exact allBits_false (selected_start h i).1 (hf _ _ b hb) _

def quickDeficit (m : Nat) (q : State) : Nat :=
  if m = 150 then m - SWAR.fast152 (q.gaps >>> 1) else
  if m = 165 then m - SWAR.fast168 (q.gaps >>> 1) else deficit m q

theorem quickDeficit_eq (m : Nat) (q : State) : quickDeficit m q = deficit m q := by
  by_cases h : m = 150
  · subst m
    simp only [quickDeficit,↓reduceIte,SWAR.fast152_eq,deficit]
  · by_cases hh : m = 165
    · subst m
      simp only [quickDeficit,h,↓reduceIte,SWAR.fast168_eq,deficit]
    · simp [quickDeficit,h,hh]

def impossibleCapacity {m : Nat} (n k : Nat) (q : State) : Bool :=
  decide (n < q.count ∨ (n-q.count)*k < quickDeficit m q)

theorem capacity_sound {n m k} {s : Realization n m k} {q a}
    (h : Agrees s q a) : impossibleCapacity (m:=m) n k q = false := by
  simpa only [impossibleCapacity,quickDeficit_eq,run] using run_sound (Tree.capacity : Tree m) h

def removeIfImpossible {m : Nat} (n k : Nat) (q : State) (p : Mark m) : State :=
  if impossibleCapacity (m:=m) n k (add q p) then ban q p else q

theorem agrees_removeIfImpossible {n m k} {s : Realization n m k} {q a}
    (h : Agrees s q a) (p : Mark m) : Agrees s (removeIfImpossible n k q p) a := by
  unfold removeIfImpossible
  split
  next hc =>
    apply agrees_ban h
    intro hp
    exact Bool.noConfusion (hc.symm.trans (capacity_sound (agrees_add h hp)))
  next => exact h

def allowedCard (m : Nat) (q : State) := popBytes ((m+8)/8) q.allowed

theorem le_allowedCard {n m k} {s : Realization n m k} {q a} (h : Agrees s q a) :
    n ≤ allowedCard m q := by
  rw [← s.card_marks]
  dsimp only [allowedCard]
  rw [popBytes_eq,bitSum_card]
  apply Finset.card_le_card_of_injOn Fin.val
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := x.isLt; omega),h.allowed x hx⟩
  · exact Fin.val_injective.injOn

end Graceful15.FormalSearch.BitTree
