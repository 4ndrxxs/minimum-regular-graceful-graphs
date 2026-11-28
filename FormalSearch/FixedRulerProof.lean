import ExtremalFamily
import RulerCatalogue

/-! Reflection of fixed-ruler obstructions in a bounded integer calculation. -/
namespace Graceful15.FixedRuler
open Finset Family
open FormalSearch (Mark Realization)
open FormalSearch.Catalogue (Label Supports Rule endpoint_sum chosen_gap)

/-- The forward table lists labels in order. A second table sends labels to bit
positions used by the certificates. The soundness proof permits any such map. -/
structure Board where
  labels : ℕ
  inverse : ℕ

def Board.label (b : Board) : V24 → Label := (Table.mk b.labels 0 0).label
def Board.set (b : Board) := univ.image b.label
def Board.index (b : Board) (v : ℕ) := (b.inverse >>> (5*v)) % 32
def Board.policy (b : Board) (banned : ℕ) : Rule := fun d a =>
  !(banned.testBit (24*b.index a+b.index (a+d)))
def Possible (b : Board) (banned : ℕ) := Supports b.set (b.policy banned)

def digit (word n : ℕ) := (word >>> (11*n)) % 2048
def weight (b : Board) (h : ℕ) (v : Label) := digit h (b.index v.val)
def upper (u d : ℕ) := digit u (d-1)

def allPairs (b : Board) (banned : ℕ) (p : Label → Label → Bool) : Bool :=
  allBefore 24 fun i => allBefore 24 fun j =>
    let x := b.label (ix i)
    let y := b.label (ix j)
    if x<y ∧ b.policy banned (y.val-x.val) x.val=true then p x y else true

private theorem checkPairs {b banned p} (h : allPairs b banned p=true)
    {x y : Label} (hx : x∈b.set) (hy : y∈b.set) (lt : x<y)
    (allowed : b.policy banned (y.val-x.val) x.val=true) : p x y=true := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have e := allBefore_spec (allBefore_spec h i.isLt) j.isLt
  simpa only [ix_val, lt, allowed, and_self, ite_true] using e

private theorem edgeCheck {s : Realization 24 180 15} {b banned p}
    (hs : s.marks=b.set) (allowed : ∀ d, b.policy banned (d.val+1) (s.edge d).1.val=true)
    (h : allPairs b banned p=true) (d : Fin 180) : p (s.edge d).1 (s.edge d).2=true := by
  have contained := s.endpoints d
  rw [hs] at contained
  exact checkPairs h contained.1 contained.2 (s.ordered d) (by rw [chosen_gap]; exact allowed d)

private theorem sumBefore_range' (n : ℕ) (f : ℕ → ℕ) : sumBefore n f=∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumBefore]
  | succ n ih => rw [sumBefore,ih,sum_range_succ]

def vertexSum (b : Board) (h : ℕ) :=
  sumBefore 24 (fun i => weight b h (b.label (ix i)))
def gapSum (u : ℕ) := sumBefore 180 (fun i => upper u (i+1))

private theorem vertexSum_spec (b : Board) (h : ℕ) (inj : Function.Injective b.label) :
    vertexSum b h = ∑ v∈b.set, weight b h v := by
  unfold vertexSum Board.set
  rw [sum_image (fun _ _ _ _ e => inj e),sumBefore_range',← Fin.sum_univ_eq_sum_range]
  simp

private theorem gapSum_spec (u : ℕ) : gapSum u = ∑ d : Fin 180, upper u (d.val+1) := by
  rw [gapSum,sumBefore_range',← Fin.sum_univ_eq_sum_range]

def greater (b : Board) (banned h u : ℕ) := allPairs b banned (fun x y =>
  decide (weight b h x+weight b h y ≤ upper u (y.val-x.val)))

private theorem costs {b q h u} {s : Realization 24 180 15} (hs : s.marks=b.set)
    (hr : ∀ d, b.policy q (d.val+1) (s.edge d).1.val=true)
    (ok : greater b q h u=true) (d : Fin 180) :
    weight b h (s.edge d).1 + weight b h (s.edge d).2 ≤ upper u (d.val+1) := by
  have e := of_decide_eq_true (edgeCheck hs hr ok d)
  simpa only [chosen_gap] using e

private theorem endpointTotal {b h} {s : Realization 24 180 15} (hs : s.marks=b.set)
    (inj : Function.Injective b.label) :
    (∑ d, (weight b h (s.edge d).1 + weight b h (s.edge d).2)) = 15 * vertexSum b h := by
  rw [endpoint_sum,hs,vertexSum_spec _ _ inj]
  simp [mul_sum]

theorem integer_excludes (b : Board) (q h u : ℕ) (inj : Function.Injective b.label)
    (ok : greater b q h u=true) (strict : gapSum u < 15 * vertexSum b h) : ¬ Possible b q := by
  rintro ⟨s,hs,hr⟩
  have bound := sum_le_sum (s:=univ) (fun d _ => costs hs hr ok d)
  rw [endpointTotal hs inj,← gapSum_spec] at bound
  omega

def parityPairs (b : Board) (q h u : ℕ) := allPairs b q (fun x y =>
  (weight b h x+weight b h y)%2 == (upper u (y.val-x.val))%2)

theorem parity_excludes (b : Board) (q h u : ℕ) (inj : Function.Injective b.label)
    (ok : parityPairs b q h u=true) (different : gapSum u % 2 ≠ (15*vertexSum b h)%2) :
    ¬ Possible b q := by
  rintro ⟨s,hs,hr⟩
  have e (d : Fin 180) : ((weight b h (s.edge d).1+weight b h (s.edge d).2 : ℕ) : ZMod 2)
        = (upper u (d.val+1) : ZMod 2) := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
    simpa only [chosen_gap] using beq_iff_eq.mp (edgeCheck hs hr ok d)
  have total := sum_congr (s₁:=univ) rfl (fun d _ => e d)
  rw [← Nat.cast_sum,← Nat.cast_sum,endpointTotal hs inj,← gapSum_spec] at total
  exact different ((ZMod.natCast_eq_natCast_iff' _ _ _).mp total.symm)

/-- If the total weight equals the sum of the per-gap ceilings, each
selected edge attains its ceiling. This discards a whole face complement at once. -/
def facePairs (b : Board) (q next h u : ℕ) := allPairs b q (fun x y =>
  let d := y.val-x.val
  decide (weight b h x+weight b h y ≠ upper u d) || b.policy next d x.val)

theorem face_excludes (b : Board) (q next h u : ℕ) (inj : Function.Injective b.label)
    (bound : greater b q h u=true) (tight : gapSum u=15*vertexSum b h)
    (subset : facePairs b q next h u=true) (empty : ¬ Possible b next) : ¬ Possible b q := by
  rintro ⟨s,hs,hr⟩
  have each := costs hs hr bound
  have total : (∑ d, (weight b h (s.edge d).1+weight b h (s.edge d).2)) =
      ∑ d : Fin 180, upper u (d.val+1) := by
    rw [endpointTotal hs inj,← gapSum_spec,tight]
  have equal := (sum_eq_sum_iff_of_le (fun d (_ : d∈univ) => each d)).mp total
  apply empty
  refine ⟨s,hs,fun d => ?_⟩
  have ok := edgeCheck hs hr subset d
  simpa [chosen_gap,equal d (mem_univ d)] using ok

def splitPairs (b : Board) (q yes no d a : ℕ) := allPairs b q (fun x y =>
  let g := y.val-x.val
  ((decide (g=d ∧ x.val≠a)) || b.policy yes g x.val) &&
  ((decide (g=d ∧ x.val=a)) || b.policy no g x.val))

theorem split_excludes (b : Board) (q yes no : ℕ) (d : Fin 180) (a : ℕ)
    (cover : splitPairs b q yes no (d.val+1) a=true)
    (left : ¬ Possible b yes) (right : ¬ Possible b no) : ¬ Possible b q := by
  rintro ⟨s,hs,hr⟩
  have covers (j : Fin 180) := edgeCheck hs hr cover j
  by_cases e : (s.edge d).1.val=a
  · apply left
    refine ⟨s,hs,fun j => ?_⟩
    have z := covers j
    simp only [chosen_gap,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at z
    rcases z.1 with ⟨jval,ne⟩|ok
    · have id : j=d := Fin.ext (by omega)
      exact False.elim (ne (id ▸ e))
    · exact ok
  · apply right
    refine ⟨s,hs,fun j => ?_⟩
    have z := covers j
    simp only [chosen_gap,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at z
    rcases z.2 with ⟨jval,eq⟩|ok
    · have id : j=d := Fin.ext (by omega)
      exact False.elim (e (id ▸ eq))
    · exact ok

theorem boardInjective (b : Board) (h : orderedCheck (Table.mk b.labels 0 0)=true) :
    Function.Injective b.label := by
  apply StrictMono.injective
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have exactStep := of_decide_eq_true (allBefore_spec h i.isLt)
  have hi : ix i.val=i.castSucc := Fin.ext (Nat.mod_eq_of_lt i.castSucc.isLt)
  have hj : ix (i.val+1)=i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
  change (Table.mk b.labels 0 0).label i.castSucc < (Table.mk b.labels 0 0).label i.succ
  simpa only [hi,hj] using exactStep

theorem no_graph_on_board (b : Board) (none : ¬ Possible b 0) (G : SimpleGraph V24)
    [DecidableRel G.Adj] (f : V24 → Label) (labels : univ.image f=b.set) :
    ¬ Faithful G f := by
  rintro ⟨hf,_,reg,grace⟩
  obtain ⟨s,hs⟩ := FormalSearch.realization_on_labels G f hf reg grace
  exact none ⟨s,hs.trans labels,fun d => by simp [Board.policy]⟩

def markCode (a : Finset Label) := ∑ x∈a, 2^x.val
def computedCode (b : Board) := sumBefore 24 fun i => 2^(b.label (ix i)).val

theorem computedCode_spec (b : Board) (inj : Function.Injective b.label) :
    computedCode b=markCode b.set := by
  unfold computedCode markCode Board.set
  rw [sum_image (fun _ _ _ _ e => inj e),sumBefore_range',← Fin.sum_univ_eq_sum_range]
  simp

structure Exclusion where
  board : Board
  code : ℕ
  exactCode : markCode board.set=code
  impossible : ¬ Possible board 0

def makeExclusion (b : Board) (code : ℕ) (inj : Function.Injective b.label)
    (num : computedCode b=code) (h : ¬ Possible b 0) : Exclusion :=
  ⟨b,code,(computedCode_spec b inj).symm.trans num,h⟩

theorem distinct_exclusions {n} (e : Fin n → Exclusion) (inj : Function.Injective (fun i => (e i).code)) :
    ∃ boards : Fin n → Finset Label, Function.Injective boards ∧
      ∀ i (G : SimpleGraph V24) [DecidableRel G.Adj] (f : V24 → Label),
        univ.image f=boards i → ¬ Faithful G f := by
  refine ⟨fun i => (e i).board.set,fun {i j} same => inj ?_,?_⟩
  · exact (e i).exactCode.symm.trans ((congrArg markCode same).trans (e j).exactCode)
  · intro i G inst f ha
    exact no_graph_on_board (e i).board (e i).impossible G f ha

#print axioms integer_excludes
#print axioms parity_excludes
#print axioms face_excludes
#print axioms split_excludes
#print axioms no_graph_on_board
#print axioms distinct_exclusions
end Graceful15.FixedRuler
