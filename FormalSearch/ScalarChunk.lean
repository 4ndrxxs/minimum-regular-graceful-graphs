import ChunkTape
import MaskCapacity

namespace Graceful15.FormalSearch.BitTree

/-- This tape accepts the additional scalar cross-capacity certificate. The high
part of a scalar instruction gives its nonnegative threshold. -/
def replayScalar {n m k : Nat} (refs : Array (ClosedState n m k)) (op : Nat → Nat) :
    Nat → Nat → State → Option Nat
  | 0, _, _ => none
  | depth+1, pc, q =>
    let word := op pc
    match word%256 with
    | 0 => if impossibleCapacity (m:=m) n k q then some (pc+1) else none
    | d+1 => if h : d < m then
        let child := replayScalar refs op depth
        pairFold ⟨d,h⟩ (fun ix st l r => hintedPair n k (word>>>8) ix st l r child)
          (m+1) (starts q (d+1)) q (pc+1)
      else if (d=m && useCheckpoint refs (word>>>8) q) ||
              (d=m+1 && MaskCapacity.rejects m n k (word>>>8) q)
           then some (pc+1) else none

theorem replayScalar_sound {n m k} {s : Realization n m k} (refs : Array (ClosedState n m k))
    (op : Nat → Nat) (depth pc : Nat) {q a} (h : Agrees s q a) :
    replayScalar refs op depth pc q = none := by
  induction depth generalizing pc q a with
  | zero => rfl
  | succ depth ih =>
    cases hb : op pc % 256 with
    | zero => simp [replayScalar,hb,capacity_sound h]
    | succ d =>
      by_cases hd : d < m
      · simp only [replayScalar,hb,hd,↓reduceDIte]
        exact pairFold_sound ⟨d,hd⟩ _ (fun ix _ _ _ _ h' hl hr =>
          hintedPair_sound h' hl hr _ (fun idx _ _ hg => ih idx hg) _ ix) _ _ h _
          (selected_start h ⟨d,hd⟩).1
      · simp [replayScalar,hb,hd,useCheckpoint_sound refs _ h,MaskCapacity.rejects_sound h _]

def certifyScalar {n m k : Nat} (q : State) (refs : Array (ClosedState n m k))
    (words : Array Nat) (depth stop : Nat)
    (hc : replayScalar refs (words.getD · 0) depth 0 q = some stop) : ClosedState n m k :=
  ⟨q,fun s a h => by
    have bad := hc.symm.trans (replayScalar_sound refs (words.getD · 0) depth 0 h)
    contradiction⟩

end Graceful15.FormalSearch.BitTree
