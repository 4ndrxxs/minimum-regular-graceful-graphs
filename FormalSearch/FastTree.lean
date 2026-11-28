import FastCount

namespace Graceful15.FormalSearch.BitTree

def possible (q : State) (d : Nat) : Bool := (q.allowed &&& (q.allowed >>> d)) != 0

theorem possible_weight {n m k} {s : Realization n m k} {q a}
    (h : Agrees s q a) (i : Fin m) : possible q (i.val+1) = true := by
  apply bne_iff_ne.mpr
  intro he
  obtain ⟨ha,hb⟩ := s.endpoints i
  have hd := s.weight i
  rw [Nat.dist_eq_sub_of_le (s.ordered i).le] at hd
  have hl : (s.edge i).1.val < (s.edge i).2.val := s.ordered i
  have hidx : i.val+1 + (s.edge i).1.val = (s.edge i).2.val := by omega
  have bit := congrArg (fun x : Nat => x.testBit (s.edge i).1.val) he
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,hidx,h.allowed _ ha,h.allowed _ hb,
    Bool.true_and,Nat.zero_testBit] at bit
  contradiction

inductive Tree (m : Nat) where
  | capacity
  | gap (i : Fin m)
  | split (p : Mark m) (yes no : Tree m)
  deriving Inhabited

def run {m : Nat} (n k : Nat) : Tree m → State → Bool
  | .capacity, q => decide (n < q.count ∨ (n-q.count)*k < deficit m q)
  | .gap i, q => !possible q (i.val+1)
  | .split p y z, q => run n k y (add q p) && run n k z (ban q p)

theorem run_sound {n m k} (tree : Tree m) {s : Realization n m k} {q a}
    (h : Agrees s q a) : run n k tree q = false := by
  induction tree generalizing q a with
  | capacity =>
    have hcard : q.count ≤ n := by rw [h.card, ← s.card_marks]; exact Finset.card_le_card h.sub
    have hmiss := (deficit_le_missing h).trans (missing_le_future_capacity s a h.sub)
    exact decide_eq_false (by rw [h.card] at hcard ⊢; omega)
  | gap d => simp [run,possible_weight h d]
  | split p y z hy hz =>
    by_cases hp : p ∈ s.marks
    · simp [run,hy (agrees_add h hp)]
    · simp [run,hz (agrees_ban h hp)]

abbrev Pins (m : Nat) := List (Mark m × Bool)

def pin {m : Nat} : Pins m → State → State
  | [], q => q
  | (x,true)::ps, q => pin ps (add q x)
  | (x,false)::ps, q => pin ps (ban q x)

def Fits {n m k} (s : Realization n m k) (pins : Pins m) : Prop :=
  ∀ x b, (x,b) ∈ pins → (b = true ↔ x ∈ s.marks)

theorem pin_sound {n m k} (ps : Pins m) {s : Realization n m k} {q a}
    (h : Agrees s q a) (hp : Fits s ps) : ∃ a', Agrees s (pin ps q) a' := by
  induction ps generalizing q a with
  | nil => exact ⟨a,h⟩
  | cons p ps ih =>
    obtain ⟨x,b⟩ := p
    have hx := hp x b (by simp)
    have ht : Fits s ps := fun i f hi => hp i f (List.mem_cons_of_mem _ hi)
    cases b with
    | true => exact ih (agrees_add h (hx.mp rfl)) ht
    | false => exact ih (agrees_ban h (fun hxm => Bool.false_ne_true (hx.mpr hxm))) ht

theorem checked_prefix_impossible {n m k} (ps : Pins m) (tree : Tree m)
    (checked : run n k tree (pin ps (initial m)) = true) (s : Realization n m k) :
    ¬ Fits s ps := by
  intro fit
  obtain ⟨a,ha⟩ := pin_sound ps (agrees_initial s) fit
  have hh := run_sound tree ha
  rw [checked] at hh
  contradiction

end Graceful15.FormalSearch.BitTree
