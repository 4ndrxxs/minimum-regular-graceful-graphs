import DistanceSplit

namespace Graceful15.FormalSearch.BitTree

/-- Process a possible pair, leaving the tape untouched if an endpoint is
already forbidden or one of the three incidence bounds rules it out. -/
def tryPair {m : Nat} (n k pc : Nat) (q : State) (l r : Mark m)
    (child : Nat → State → Option Nat) : Option Nat :=
  if !(q.allowed.testBit l.val && q.allowed.testBit r.val) then some pc else
  let both := add (add q l) r
  let nl := !q.yes.testBit l.val
  let nr := !q.yes.testBit r.val
  if (nl && impossibleCapacity (m:=m) n k (add q l)) ||
     (nr && impossibleCapacity (m:=m) n k (add q r)) ||
     (nl && nr && impossibleCapacity (m:=m) n k both) then some pc
  else child pc both

theorem tryPair_sound {n m k} {s : Realization n m k} {q a}
    (h : Agrees s q a) {l r : Mark m} (hl : l ∈ s.marks) (hr : r ∈ s.marks)
    (child : Nat → State → Option Nat)
    (hc : ∀ pc q' a', Agrees s q' a' → child pc q' = none) (pc : Nat) :
    tryPair n k pc q l r child = none := by
  have hx := agrees_add h hl
  have hy := agrees_add h hr
  have hb := agrees_add hx hr
  simp [tryPair,h.allowed _ hl,h.allowed _ hr,capacity_sound hx,capacity_sound hy,
    capacity_sound hb,hc _ _ _ hb]

/-- After ruling out the pair, an endpoint already in the known marks lets
us forbid its partner in subsequent children of the same distance split. -/
def afterPair {m : Nat} (q : State) (l r : Mark m) : State :=
  if q.yes.testBit l.val then ban q r else if q.yes.testBit r.val then ban q l else q

theorem agrees_afterPair {n m k} {s : Realization n m k} {q a} (h : Agrees s q a)
    {l r : Mark m} (hp : ¬(l ∈ s.marks ∧ r ∈ s.marks)) : Agrees s (afterPair q l r) a := by
  unfold afterPair
  split
  next hy => exact agrees_ban h (fun hr => hp ⟨h.sub ((h.yes _).mp hy),hr⟩)
  next =>
    split
    next hy => exact agrees_ban h (fun hl => hp ⟨hl,h.sub ((h.yes _).mp hy)⟩)
    next => exact h

def pairFold {m : Nat} (i : Fin m) (visit : Nat → State → Mark m → Mark m → Option Nat) :
    Nat → Nat → State → Nat → Option Nat
  | 0, bits, _, pc => if bits = 0 then some pc else none
  | fuel+1, bits, q, pc => if bits = 0 then some pc else
      let p := bits.log2
      let l := mark m p
      let r := mark m (p+(i.val+1))
      match visit pc q l r with
      | none => none
      | some pc' => pairFold i visit fuel (bits ^^^ 2^p) (afterPair q l r) pc'

theorem pairFold_sound {n m k} {s : Realization n m k} (i : Fin m)
    (visit : Nat → State → Mark m → Mark m → Option Nat)
    (hv : ∀ pc q' a' l r, Agrees s q' a' → l ∈ s.marks → r ∈ s.marks → visit pc q' l r = none)
    (fuel bits : Nat) {q a} (h : Agrees s q a) (pc : Nat)
    (hp : bits.testBit (s.edge i).1.val = true) : pairFold i visit fuel bits q pc = none := by
  induction fuel generalizing bits q a pc with
  | zero =>
    have hn : bits ≠ 0 := by intro he; simp [he] at hp
    simp [pairFold,hn]
  | succ fuel ih =>
    have hn : bits ≠ 0 := by intro he; simp [he] at hp
    let l := mark m bits.log2
    let r := mark m (bits.log2+(i.val+1))
    simp only [pairFold,hn,↓reduceIte]
    change (match visit pc q l r with
      | none => none
      | some pc' => pairFold i visit fuel (bits ^^^ 2^bits.log2) (afterPair q l r) pc') = none
    cases he : visit pc q l r with
    | none => rfl
    | some idx =>
      have habs : ¬(l ∈ s.marks ∧ r ∈ s.marks) := by
        rintro ⟨hl,hr⟩
        simp only [hv pc q a l r h hl hr] at he
        contradiction
      have hne : bits.log2 ≠ (s.edge i).1.val := by
        intro hval
        have ident (x : Mark m) : mark m x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
        apply habs
        simpa only [l,r,hval,(selected_start h i).2,ident] using s.endpoints i
      have hp' : (bits ^^^ 2^bits.log2).testBit (s.edge i).1.val = true := by
        simp [Nat.testBit_xor,hne,hp]
      exact ih _ (agrees_afterPair h habs) idx hp'

def pairLoop {m : Nat} (n k : Nat) (i : Fin m) (child : Nat → State → Option Nat) :=
  pairFold i (fun pc q l r => tryPair n k pc q l r child)

theorem pairLoop_sound {n m k} {s : Realization n m k} (i : Fin m)
    (child : Nat → State → Option Nat) (hc : ∀ pc q' a', Agrees s q' a' → child pc q' = none)
    (fuel bits : Nat) {q a} (h : Agrees s q a) (pc : Nat)
    (hp : bits.testBit (s.edge i).1.val = true) : pairLoop n k i child fuel bits q pc = none :=
  pairFold_sound i _ (fun ix _ _ _ _ h' hl hr => tryPair_sound h' hl hr child hc ix) _ _ h _ hp

/-- Read one decision per surviving node. Zero requests a capacity leaf,
while d+1 enumerates every viable pair at positive distance d+1. -/
def replay {m : Nat} (n k : Nat) (byte : Nat → Nat) : Nat → Nat → State → Option Nat
  | 0, _, _ => none
  | depth+1, pc, q =>
    match byte pc with
    | 0 => if impossibleCapacity (m:=m) n k q then some (pc+1) else none
    | d+1 => if h : d < m then
        pairLoop n k ⟨d,h⟩ (replay (m:=m) n k byte depth) (m+1) (starts q (d+1)) q (pc+1)
      else none

theorem replay_sound {n m k} {s : Realization n m k} (byte : Nat → Nat)
    (depth pc : Nat) {q a} (h : Agrees s q a) : replay (m:=m) n k byte depth pc q = none := by
  induction depth generalizing pc q a with
  | zero => rfl
  | succ depth ih =>
    cases hb : byte pc with
    | zero => simp [replay,hb,capacity_sound h]
    | succ d =>
      by_cases hd : d < m
      · simp only [replay,hb,hd,↓reduceDIte]
        exact pairLoop_sound ⟨d,hd⟩ _ (fun p _ _ h' => ih p h') _ _ h _ (selected_start h ⟨d,hd⟩).1
      · simp [replay,hb,hd]

def packedByte (chunks : Array Nat) (pc : Nat) : Nat :=
  (chunks.getD (pc/64) 0 >>> (8*(pc%64))) % 256

def replayPrefix (n m k fixed code depth : Nat) (chunks : Array Nat) : Option Nat :=
  replay (m:=m) n k (packedByte chunks) depth 0 (pin (prefixPins m fixed code) (initial m))

theorem replayPrefix_excludes {n m k fixed code depth chunks finish}
    (hc : replayPrefix n m k fixed code depth chunks = some finish) (s : Realization n m k) :
    ¬ Fits s (prefixPins m fixed code) := by
  intro fits
  obtain ⟨a,h⟩ := pin_sound _ (agrees_initial s) fits
  have bad := hc.symm.trans (replay_sound (packedByte chunks) depth 0 h)
  contradiction

end Graceful15.FormalSearch.BitTree
