import FastTree

namespace Graceful15.FormalSearch.BitTree

def prune {m : Nat} (n k : Nat) (ds : List (Fin m)) (q : State) : Bool :=
  (ds.any fun d => !possible q (d.val+1)) ||
    (decide (n < q.count ∨ (n-q.count)*k < m) && run n k (Tree.capacity : Tree m) q)

theorem prune_sound {n m k} {s : Realization n m k} {q a} (h : Agrees s q a)
    (ds : List (Fin m)) : prune n k ds q = false := by
  have hg : (ds.any fun d => !possible q (d.val+1)) = false := by
    apply List.any_eq_false.mpr
    intro d _; simp [possible_weight h d]
  simp [prune,hg,run_sound (Tree.capacity : Tree m) h]

def bounded {m : Nat} (n k : Nat) (ds : List (Fin m)) : List (Mark m) → State → Bool
  | [], q => prune n k ds q
  | p::ps, q => prune n k ds q ||
      (bounded n k ds ps (add q p) && bounded n k ds ps (ban q p))

theorem bounded_sound {n m k} {s : Realization n m k} {q a} (h : Agrees s q a)
    (ds : List (Fin m)) (ps : List (Mark m)) : bounded n k ds ps q = false := by
  induction ps generalizing q a with
  | nil => exact prune_sound h ds
  | cons p ps ih =>
    by_cases hx : p ∈ s.marks
    · simp [bounded,prune_sound h ds,ih (agrees_add h hx)]
    · simp [bounded,prune_sound h ds,ih (agrees_ban h hx)]

def mark (m x : Nat) : Mark m := ⟨x % (m+1),Nat.mod_lt _ (by omega)⟩

/-- The lower and upper two bits for step t encode the left and right mark.
The first endpoint pair uses the least significant two bits. -/
def prefixPins (m depth code : Nat) : Pins m :=
  [(0,true),(Fin.last m,true)] ++ (List.range depth).flatMap fun i =>
    [(mark m (i+1), code.testBit (2*i)), (mark m (m-(i+1)),code.testBit (2*i+1))]

def pivots (m fixed extra : Nat) : List (Mark m) :=
  (List.range extra).map fun j =>
    let t := fixed+1+j/2
    mark m (if j%2=0 then t else m-t)

def highWeights (m depth : Nat) : List (Fin m) :=
  (List.range (min m depth)).filterMap fun i =>
    if h : m-(i+2)<m then some ⟨m-(i+2),h⟩ else none

def checkPrefix (n m k fixed extra code : Nat) : Bool :=
  bounded n k (highWeights m (2*fixed+extra+4)) (pivots m fixed extra)
    (pin (prefixPins m fixed code) (initial m))

theorem checkPrefix_excludes {n m k fixed extra code : Nat}
    (hc : checkPrefix n m k fixed extra code = true) (s : Realization n m k) :
    ¬ Fits s (prefixPins m fixed code) := by
  intro fit
  obtain ⟨a,h⟩ := pin_sound _ (agrees_initial s) fit
  exact Bool.noConfusion (hc.symm.trans (bounded_sound h _ _))

end Graceful15.FormalSearch.BitTree
