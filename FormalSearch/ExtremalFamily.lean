import FastCount
import Result
import Mathlib.Tactic

/-! A certificate of a family of mutually nonisomorphic degree-fifteen graceful graphs. -/
namespace Graceful15.Family
open Finset
open FormalSearch.BitTree (bitSum bitSum_card popBytes popBytes_eq)

abbrev V24 := Fin 24

/-- This counts the two orderings of a triangle through the specified vertex. -/
def localCount (G : SimpleGraph V24) [DecidableRel G.Adj] (v : V24) : ℕ :=
  ∑ a : V24, if G.Adj v a then ∑ b : V24, (if G.Adj v b ∧ G.Adj a b then 1 else 0) else 0

def signature (G : SimpleGraph V24) [DecidableRel G.Adj] : ℕ :=
  ∑ v : V24, 32 ^ localCount G v

theorem localCount_iso {G H : SimpleGraph V24} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V24) : localCount G v = localCount H (e v) := by
  unfold localCount
  apply Fintype.sum_equiv e.toEquiv
  intro a
  change (if G.Adj v a then _ else _) = (if H.Adj (e v) (e a) then _ else _)
  simp only [e.map_adj_iff]
  split
  · apply Fintype.sum_equiv e.toEquiv
    intro b
    change (if G.Adj v b ∧ G.Adj a b then 1 else 0) =
      (if H.Adj (e v) (e b) ∧ H.Adj (e a) (e b) then 1 else 0)
    simp only [e.map_adj_iff]
  · rfl

theorem signature_iso {G H : SimpleGraph V24} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : signature G = signature H := by
  apply Fintype.sum_equiv e.toEquiv
  intro v
  exact congrArg ((32:ℕ) ^ ·) (localCount_iso e v)

/-- Vertices are in increasing label order. The three integers store 8-bit
labels, 10-bit pairs of vertex indices and 24-bit adjacency rows, respectively. -/
structure Table where
  labels : ℕ
  pairs : ℕ
  rows : ℕ

def ix (i : ℕ) : V24 := ⟨i%24,Nat.mod_lt _ (by decide)⟩
@[simp] theorem ix_val (i : V24) : ix i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def Table.label (t : Table) (i : V24) : Fin 181 :=
  ⟨((t.labels >>> (8*i.val)) % 256) % 181,Nat.mod_lt _ (by decide)⟩
def Table.atGap (t : Table) (d : ℕ) : V24 × V24 :=
  let u := t.pairs >>> (10*(d-1))
  (ix (u % 32), ix ((u >>> 5) % 32))
def Table.gap (t : Table) (i j : V24) : ℕ := Nat.dist (t.label i).val (t.label j).val
def Table.row (t : Table) (v : V24) : ℕ := (t.rows >>> (24*v.val)) % 16777216

def Table.graph (t : Table) : SimpleGraph V24 where
  Adj i j := i≠j ∧ t.atGap (t.gap i j)=(min i j,max i j)
  symm := ⟨fun i j h => by
    refine ⟨Ne.symm h.1,?_⟩
    change t.atGap (Nat.dist (t.label j).val (t.label i).val)=_
    rw [Nat.dist_comm,min_comm j i,max_comm j i]
    exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (t : Table) : DecidableRel t.graph.Adj := fun i j =>
  inferInstanceAs (Decidable (i≠j ∧ t.atGap (t.gap i j)=(min i j,max i j)))

theorem finite_pop (bits : ℕ) : (∑ b : V24, if bits.testBit b.val then 1 else 0) =
    popBytes 3 bits := by
  rw [popBytes_eq,bitSum_card]
  exact (Fin.sum_univ_eq_sum_range (fun i => if bits.testBit i then 1 else 0) 24).trans
    (sum_boole (fun i => bits.testBit i=true) (range 24))

def Table.local (t : Table) (v : V24) : ℕ :=
  ∑ a : V24, if (t.row v).testBit a.val then popBytes 3 (t.row v &&& t.row a) else 0

theorem Table.local_eq (t : Table)
    (rows : ∀ i j, t.graph.Adj i j ↔ (t.row i).testBit j.val=true)
    (v : V24) : localCount t.graph v = t.local v := by
  unfold localCount Table.local
  apply sum_congr rfl
  intro a _
  simp only [rows]
  split
  · rw [← finite_pop]
    apply sum_congr rfl
    intro b _
    simp only [Nat.testBit_and,Bool.and_eq_true]
  · rfl

def Faithful (G : SimpleGraph V24) [DecidableRel G.Adj] (f : V24 → Fin 181) : Prop :=
  Function.Injective f ∧ G.edgeFinset.card=180 ∧ G.IsRegularOfDegree 15 ∧
    ∀ d : ℕ, 0<d → d≤180 → ∃! p : V24 × V24,
      p.1<p.2 ∧ G.Adj p.1 p.2 ∧ Nat.dist (f p.1).val (f p.2).val=d

def RealizesSignature (z : ℕ) : Prop :=
  ∃ (G : SimpleGraph V24) (_ : DecidableRel G.Adj) (f : V24 → Fin 181), Faithful G f ∧ signature G=z

theorem certify (t : Table) (z : ℕ)
    (inj : ∀ i j, t.label i = t.label j → i=j)
    (valid : ∀ d : Fin 180, let p := t.atGap (d.val+1)
      p.1<p.2 ∧ t.gap p.1 p.2=d.val+1)
    (rows : ∀ i j, t.graph.Adj i j ↔ (t.row i).testBit j.val=true)
    (degree : ∀ v, popBytes 3 (t.row v)=15)
    (measure : (∑ v : V24, 32 ^ t.local v)=z) : RealizesSignature z := by
  have reg : t.graph.IsRegularOfDegree 15 := by
    intro v
    rw [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter,card_filter]
    simp only [rows]
    exact (finite_pop (t.row v)).trans (degree v)
  have size := t.graph.sum_degrees_eq_twice_card_edges
  simp only [reg.degree_eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at size
  refine ⟨t.graph,inferInstance,t.label,⟨fun {_ _} => inj _ _, by omega,reg,?_⟩,?_⟩
  · intro d hp hb
    let x : Fin 180 := ⟨d-1,by omega⟩
    have hx : x.val+1=d := by dsimp [x]; omega
    have h := valid x
    rw [hx] at h
    refine ⟨t.atGap d,⟨h.1,?_,h.2⟩,?_⟩
    · refine ⟨h.1.ne,?_⟩
      rw [h.2,min_eq_left h.1.le,max_eq_right h.1.le]
    · rintro ⟨i,j⟩ ⟨ord,adj,g⟩
      have e := adj.2
      change t.gap i j=d at g
      change t.atGap (t.gap i j)=(min i j,max i j) at e
      rw [g,min_eq_left ord.le,max_eq_right ord.le] at e
      exact e.symm
  · unfold signature
    simpa only [t.local_eq rows] using measure

def allBefore : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBefore n f && f n

theorem allBefore_spec {n f} (h : allBefore n f=true) {j : ℕ} (hj : j<n) : f j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have good : allBefore n f=true ∧ f n=true := by simpa only [allBefore,Bool.and_eq_true] using h
    obtain ⟨lo,hi⟩ := good
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
    · exact ih lo lt
    · exact hi

def sumBefore : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => sumBefore n f + f n

private theorem sumBefore_range (n : ℕ) (f : ℕ → ℕ) : sumBefore n f=∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumBefore]
  | succ n ih => rw [sumBefore,ih,sum_range_succ]

private theorem sumBefore_vertices (f : V24 → ℕ) :
    sumBefore 24 (fun i => f (ix i)) = ∑ i : V24, f i := by
  rw [sumBefore_range,← Fin.sum_univ_eq_sum_range]
  simp

def orderedCheck (t : Table) := allBefore 23 (fun i => decide (t.label (ix i) < t.label (ix (i+1))))
def pairCheck (t : Table) := allBefore 180 (fun i =>
  let p := t.atGap (i+1)
  decide (p.1<p.2 ∧ t.gap p.1 p.2=i+1))
def rowsCheck (t : Table) := allBefore 24 (fun i => allBefore 24 (fun j =>
  decide (t.graph.Adj (ix i) (ix j)) == (t.row (ix i)).testBit j))
def degreeCheck (t : Table) := allBefore 24 (fun i => popBytes 3 (t.row (ix i)) == 15)

def measured (t : Table) := sumBefore 24 (fun i =>
  32 ^ sumBefore 24 (fun j =>
    if (t.row (ix i)).testBit (ix j).val then popBytes 3 (t.row (ix i) &&& t.row (ix j)) else 0))

private theorem measured_spec (t : Table) : measured t = ∑ i : V24, 32 ^ t.local i := by
  unfold measured Table.local
  conv_rhs =>
    rw [← sumBefore_vertices]
    arg 2
    intro i
    rw [← sumBefore_vertices]

theorem checked (t : Table) (z : ℕ)
    (order : orderedCheck t=true) (pairs : pairCheck t=true) (bits : rowsCheck t=true)
    (degrees : degreeCheck t=true) (sig : measured t=z) : RealizesSignature z := by
  apply certify t z
  · have strict : StrictMono t.label := Fin.strictMono_iff_lt_succ.mpr (fun i => by
      have h := of_decide_eq_true (allBefore_spec order i.isLt)
      have hi : ix i.val = i.castSucc := Fin.ext (Nat.mod_eq_of_lt i.castSucc.isLt)
      have hj : ix (i.val+1) = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
      simpa only [hi,hj] using h)
    exact fun _ _ he => strict.injective he
  · intro d
    exact of_decide_eq_true (allBefore_spec pairs d.isLt)
  · intro i j
    have h := beq_iff_eq.mp (allBefore_spec (allBefore_spec bits i.isLt) j.isLt)
    simpa only [ix_val, decide_eq_true_eq] using congrArg (· = true) h |> Iff.of_eq
  · intro i
    simpa only [ix_val] using beq_iff_eq.mp (allBefore_spec degrees i.isLt)
  · exact (measured_spec t).symm.trans sig

structure Entry where
  value : ℕ
  certified : RealizesSignature value

theorem mutually_distinct {n : ℕ} (e : Fin n → Entry)
    (unique : Function.Injective (fun i => (e i).value)) :
    ∃ (graphs : Fin n → SimpleGraph V24) (decs : ∀ i, DecidableRel (graphs i).Adj)
      (f : Fin n → V24 → Fin 181), (∀ i, @Faithful (graphs i) (decs i) (f i)) ∧
      ∀ i j, i≠j → IsEmpty (graphs i ≃g graphs j) := by
  classical
  have exists_at (i : Fin n) := (e i).certified
  choose G inst f proof using exists_at
  refine ⟨G,inst,f,fun i => (proof i).1,?_⟩
  intro i j ne
  refine ⟨fun iso => ne (unique ?_)⟩
  exact (proof i).2.symm.trans ((@signature_iso (G i) (G j) (inst i) (inst j) iso).trans (proof j).2)

#print axioms certify
#print axioms checked
#print axioms mutually_distinct
end Graceful15.Family
