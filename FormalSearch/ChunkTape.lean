import Tape

namespace Graceful15.FormalSearch.BitTree

deriving instance DecidableEq for State

/-- A checkpoint carries its exact numeric state and a proved exclusion. -/
structure ClosedState (n m k : Nat) where
  state : State
  excludes : ∀ (s : Realization n m k) a, Agrees s state a → False

def useCheckpoint {n m k} (refs : Array (ClosedState n m k)) (id : Nat) (q : State) : Bool :=
  match refs[id]? with
  | none => false
  | some c => decide (c.state = q)

theorem useCheckpoint_sound {n m k} (refs : Array (ClosedState n m k))
    (id : Nat) {s : Realization n m k} {q a} (h : Agrees s q a) : useCheckpoint refs id q = false := by
  unfold useCheckpoint
  cases he : refs[id]? with
  | none => rfl
  | some c =>
    apply decide_eq_false
    intro hq
    exact c.excludes s a (hq ▸ h)

def hintedPair {m : Nat} (n k hint pc : Nat) (q : State) (l r : Mark m)
    (child : Nat → State → Option Nat) : Option Nat :=
  if !(q.allowed.testBit l.val && q.allowed.testBit r.val) then some pc else
  let both := add (add q l) r
  if hint.testBit l.val then child pc both else
    if impossibleCapacity (m:=m) n k both ||
       (!q.yes.testBit l.val && impossibleCapacity (m:=m) n k (add q l)) ||
       (!q.yes.testBit r.val && impossibleCapacity (m:=m) n k (add q r))
    then some pc else none

theorem hintedPair_sound {n m k} {s : Realization n m k} {q a}
    (h : Agrees s q a) {l r : Mark m} (hl : l ∈ s.marks) (hr : r ∈ s.marks)
    (child : Nat → State → Option Nat)
    (hc : ∀ pc q' a', Agrees s q' a' → child pc q' = none) (hint pc : Nat) :
    hintedPair n k hint pc q l r child = none := by
  have hx := agrees_add h hl
  have hy := agrees_add h hr
  have hb := agrees_add hx hr
  simp [hintedPair,h.allowed _ hl,h.allowed _ hr,capacity_sound hx,capacity_sound hy,
    capacity_sound hb,hc _ _ _ hb]

/-- Each instruction's low byte names a weight. Its upper bits identify the
lower endpoints with subtrees. The other cases require a degree contradiction.
Low byte m+1 reuses a separately checked exact-state checkpoint. -/
def replayChunk {n m k : Nat} (refs : Array (ClosedState n m k)) (op : Nat → Nat) :
    Nat → Nat → State → Option Nat
  | 0, _, _ => none
  | depth+1, pc, q =>
    let word := op pc
    match word%256 with
    | 0 => if impossibleCapacity (m:=m) n k q then some (pc+1) else none
    | d+1 => if h : d < m then
        let child := replayChunk refs op depth
        pairFold ⟨d,h⟩ (fun ix st l r => hintedPair n k (word>>>8) ix st l r child)
          (m+1) (starts q (d+1)) q (pc+1)
      else if d = m && useCheckpoint refs (word>>>8) q then some (pc+1) else none

theorem replayChunk_sound {n m k} {s : Realization n m k} (refs : Array (ClosedState n m k))
    (op : Nat → Nat) (depth pc : Nat) {q a} (h : Agrees s q a) :
    replayChunk refs op depth pc q = none := by
  induction depth generalizing pc q a with
  | zero => rfl
  | succ depth ih =>
    cases hb : op pc % 256 with
    | zero => simp [replayChunk,hb,capacity_sound h]
    | succ d =>
      by_cases hd : d < m
      · simp only [replayChunk,hb,hd,↓reduceDIte]
        exact pairFold_sound ⟨d,hd⟩ _ (fun ix _ _ _ _ h' hl hr =>
          hintedPair_sound h' hl hr _ (fun idx _ _ hg => ih idx hg) _ ix) _ _ h _
          (selected_start h ⟨d,hd⟩).1
      · simp [replayChunk,hb,hd,useCheckpoint_sound refs _ h]

def certifyChunk {n m k : Nat} (q : State) (refs : Array (ClosedState n m k))
    (words : Array Nat) (depth stop : Nat)
    (hc : replayChunk refs (words.getD · 0) depth 0 q = some stop) : ClosedState n m k :=
  ⟨q,fun s a h => by
    have bad := hc.symm.trans (replayChunk_sound refs (words.getD · 0) depth 0 h)
    contradiction⟩

theorem closedPrefix {n m k fixed code : Nat} (c : ClosedState n m k)
    (hc : c.state = pin (prefixPins m fixed code) (initial m)) (s : Realization n m k) :
    ¬ Fits s (prefixPins m fixed code) := by
  intro fit
  obtain ⟨a,h⟩ := pin_sound _ (agrees_initial s) fit
  exact c.excludes s a (hc ▸ h)

end Graceful15.FormalSearch.BitTree
