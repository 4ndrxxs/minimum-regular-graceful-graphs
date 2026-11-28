import FixedRulerProof
import SeparatedBlocks

/-! Count the vertex-label sets admitting a graceful graph, using the published
cardinality of the complete oriented rulers as an explicit hypothesis. -/
namespace Graceful15.LabelSets
open Finset Family FixedRuler
open FormalSearch.Catalogue (Label)

def Complete (a : Finset Label) : Prop := a.card=24 ∧
  ∀ d : Fin 180, ∃ x∈a, ∃ y∈a, Nat.dist x.val y.val=d.val+1

def HasGraph (a : Finset Label) : Prop :=
  ∃ (G : SimpleGraph V24) (_ : DecidableRel G.Adj) (f : V24 → Label),
    Faithful G f ∧ univ.image f=a

theorem HasGraph.complete {a} (h : HasGraph a) : Complete a := by
  obtain ⟨G,inst,f,⟨hi,_,_,h⟩,rfl⟩ := h
  refine ⟨by rw [card_image_of_injective _ hi]; simp,?_⟩
  intro d
  obtain ⟨⟨i,j⟩,prop,_⟩ := h (d.val+1) (by omega) (by have := d.isLt; omega)
  exact ⟨f i,mem_image_of_mem _ (mem_univ _),f j,mem_image_of_mem _ (mem_univ _),prop.2.2⟩

def rev (x : Label) : Label := ⟨180-x.val,by omega⟩
@[simp] theorem rev_rev (x : Label) : rev (rev x)=x := by
  apply Fin.ext
  change 180-(180-x.val)=x.val
  have := x.isLt
  omega
theorem rev_inj : Function.Injective rev := Function.LeftInverse.injective rev_rev
@[simp] theorem rev_dist (x y : Label) : Nat.dist (rev x).val (rev y).val=Nat.dist x.val y.val := by
  have := x.isLt
  have := y.isLt
  unfold rev Nat.dist
  simp only
  omega
def reflected (a : Finset Label) := a.image rev
@[simp] theorem reflected_twice (a : Finset Label) : reflected (reflected a)=a := by
  simp [reflected,image_image,Function.comp_def]

theorem Complete.reflects {a} (h : Complete a) : Complete (reflected a) := by
  refine ⟨(card_image_of_injective _ rev_inj).trans h.1,?_⟩
  intro d
  obtain ⟨x,hx,y,hy,eq⟩ := h.2 d
  exact ⟨rev x,mem_image_of_mem _ hx,rev y,mem_image_of_mem _ hy,(rev_dist x y).trans eq⟩

theorem HasGraph.reflects {a} (h : HasGraph a) : HasGraph (reflected a) := by
  obtain ⟨G,inst,f,⟨inj,card,reg,dists⟩,rfl⟩ := h
  refine ⟨G,inst,rev ∘ f,⟨rev_inj.comp inj,card,reg,?_⟩,?_⟩
  · simpa only [Function.comp_apply,rev_dist] using dists
  · simp [reflected,image_image]

theorem hasGraph_reflected (a) : HasGraph (reflected a) ↔ HasGraph a :=
  ⟨fun h => by simpa using h.reflects,HasGraph.reflects⟩

noncomputable def rulers : Finset (Finset Label) := by classical exact univ.filter Complete
noncomputable def supporting : Finset (Finset Label) := by classical exact rulers.filter HasGraph

def canonical (a : Finset Label) : Prop := markCode a < markCode (reflected a)
noncomputable def canonicalSupporting : Finset (Finset Label) := by
  classical exact supporting.filter canonical

structure Outcome (yes : Bool) where
  marks : Finset Label
  complete : Complete marks
  answer : if yes then HasGraph marks else ¬ HasGraph marks
  code : ℕ
  correct : markCode marks=code

def flip {yes} (e : Outcome yes) (k : ℕ) (eq : markCode (reflected e.marks)=k) : Outcome yes where
  marks := reflected e.marks
  complete := e.complete.reflects
  answer := by
    cases yes with
    | false => exact fun h => e.answer ((hasGraph_reflected _).mp h)
    | true => exact e.answer.reflects
  code := k
  correct := eq

def reverseCode (b : Board) := sumBefore 24 fun i => 2^(180-(b.label (ix i)).val)
private theorem sumBefore_range' (n : ℕ) (f : ℕ → ℕ) : sumBefore n f=∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumBefore]
  | succ n ih => rw [sumBefore,ih,sum_range_succ]

theorem reverseCode_spec (b : Board) (inj : Function.Injective b.label) :
    reverseCode b=markCode (reflected b.set) := by
  unfold reverseCode reflected markCode Board.set
  rw [sum_image (fun _ _ _ _ e => rev_inj e),sum_image (fun _ _ _ _ e => inj e),
    sumBefore_range',← Fin.sum_univ_eq_sum_range]
  simp [rev]

theorem ruler_certified (b : Board) (pairs : ℕ) (inj : Function.Injective b.label)
    (ok : pairCheck (Table.mk b.labels pairs 0)=true) : Complete b.set := by
  refine ⟨by unfold Board.set; rw [card_image_of_injective _ inj]; simp,?_⟩
  intro d
  let t := Table.mk b.labels pairs 0
  let p := t.atGap (d.val+1)
  have ht := of_decide_eq_true (allBefore_spec ok d.isLt)
  exact ⟨b.label p.1,mem_image_of_mem _ (mem_univ _),b.label p.2,mem_image_of_mem _ (mem_univ _),ht.2⟩

def negative (e : Exclusion) (pairs : ℕ) (inj : Function.Injective e.board.label)
    (good : pairCheck (Table.mk e.board.labels pairs 0)=true) : Outcome false where
  marks := e.board.set
  complete := ruler_certified e.board pairs inj good
  answer := by
    rintro ⟨G,inst,f,h,ha⟩
    exact no_graph_on_board e.board e.impossible G f ha h
  code := e.code
  correct := e.exactCode

private theorem faithful_table (t : Table) (inj : Function.Injective t.label)
    (valid : pairCheck t=true) (rowsOk : rowsCheck t=true) (ds : degreeCheck t=true) : Faithful t.graph t.label := by
  have rows (i j : V24) : t.graph.Adj i j ↔ (t.row i).testBit j.val=true := by
    have h := beq_iff_eq.mp (allBefore_spec (allBefore_spec rowsOk i.isLt) j.isLt)
    simpa only [ix_val,decide_eq_true_eq] using congrArg (· = true) h |> Iff.of_eq
  have reg : t.graph.IsRegularOfDegree 15 := by
    intro v
    rw [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter,card_filter]
    simp only [rows]
    refine (finite_pop (t.row v)).trans ?_
    simpa only [ix_val] using beq_iff_eq.mp (allBefore_spec ds v.isLt)
  have size := t.graph.sum_degrees_eq_twice_card_edges
  simp only [reg.degree_eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at size
  refine ⟨inj,by omega,reg,?_⟩
  intro d hp hb
  let x : Fin 180 := ⟨d-1,by omega⟩
  have hx : x.val+1=d := by dsimp [x]; omega
  have h := of_decide_eq_true (allBefore_spec valid x.isLt)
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

def positive (b : Board) (p r k : ℕ) (inj : Function.Injective b.label)
    (num : computedCode b=k)
    (pairs : pairCheck (Table.mk b.labels p r)=true) (rows : rowsCheck (Table.mk b.labels p r)=true)
    (degs : degreeCheck (Table.mk b.labels p r)=true) : Outcome true := by
  let t := Table.mk b.labels p r
  have h : HasGraph b.set := ⟨t.graph,inferInstance,t.label,faithful_table t inj pairs rows degs,rfl⟩
  exact ⟨b.set,h.complete,h,k,(computedCode_spec b inj).symm.trans num⟩

private theorem outcome_injective {n yes} (f : Fin n → Outcome yes)
    (inj : Function.Injective (fun i => (f i).code)) : Function.Injective (fun i => (f i).marks) :=
  fun {i j} eq => inj ((f i).correct.symm.trans ((congrArg markCode eq).trans (f j).correct))

private theorem count_inside {n yes} (f : Fin n → Outcome yes)
    (inj : Function.Injective (fun i => (f i).code)) (s : Finset (Finset Label))
    (h : ∀ i, (f i).marks∈s) : n ≤ s.card := by
  classical
  have sub : univ.image (fun i => (f i).marks) ⊆ s := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h i
  have le := card_le_card sub
  simpa only [card_image_of_injective _ (outcome_injective f inj),card_univ,Fintype.card_fin] using le

theorem count_supporting {p n} (yes : Fin p → Outcome true) (no : Fin n → Outcome false)
    (incy : Function.Injective (fun i => (yes i).code)) (incn : Function.Injective (fun i => (no i).code))
    (published : rulers.card=p+n) : supporting.card=p := by
  classical
  have lower := count_inside yes incy supporting (fun i => by
    simp only [supporting,rulers,mem_filter,mem_univ,true_and]
    exact ⟨(yes i).complete,(yes i).answer⟩)
  have upper := count_inside no incn (rulers.filter (fun a => ¬HasGraph a)) (fun i => by
    simp only [rulers,mem_filter,mem_univ,true_and]
    exact ⟨(no i).complete,(no i).answer⟩)
  have partition := card_filter_add_card_filter_not (s:=rulers) HasGraph
  change (rulers.filter HasGraph).card=p
  change p≤(rulers.filter HasGraph).card at lower
  omega

structure Ranked (yes small : Bool) where
  entry : Outcome yes
  side : if small then canonical entry.marks else ¬ canonical entry.marks

def Ranked.key {yes small} (r : Ranked yes small) := r.entry.code

def putOnSide {yes} (e : Outcome yes) (mirror : ℕ)
    (mirrorValue : markCode (reflected e.marks)=mirror) (side : Bool)
    (order : decide (e.code<mirror)=side) : Ranked yes side := by
  refine ⟨e,?_⟩
  cases side with
  | true =>
    change markCode e.marks<markCode (reflected e.marks)
    rw [e.correct,mirrorValue]
    exact of_decide_eq_true order
  | false =>
    change ¬ markCode e.marks<markCode (reflected e.marks)
    rw [e.correct,mirrorValue]
    exact of_decide_eq_false order

theorem flip_back {yes} (e : Outcome yes) (k : ℕ) (eq : markCode (reflected e.marks)=k) :
    markCode (reflected (flip e k eq).marks)=e.code := by
  change markCode (reflected (reflected e.marks))=e.code
  rw [reflected_twice,e.correct]

private theorem rankBound {n yes side} (f : Fin n → Ranked yes side)
    (inj : Function.Injective (fun i => (f i).key)) (s : Finset (Finset Label))
    (h : ∀ i, (f i).entry.marks∈s) : n≤s.card :=
  count_inside (fun i => (f i).entry) inj s h

theorem classify {p n} (ys : Fin p → Ranked true true) (yl : Fin p → Ranked true false)
    (ns : Fin n → Ranked false true) (nl : Fin n → Ranked false false)
    (hy : Function.Injective (fun i => (ys i).key)) (hy' : Function.Injective (fun i => (yl i).key))
    (hn : Function.Injective (fun i => (ns i).key)) (hn' : Function.Injective (fun i => (nl i).key))
    (published : rulers.card=2*p+2*n) : supporting.card=2*p ∧ canonicalSupporting.card=p := by
  classical
  let rejected := rulers.filter (fun a => ¬HasGraph a)
  have ya := rankBound ys hy (supporting.filter canonical) (fun i => by
    simp only [supporting,rulers,mem_filter,mem_univ,true_and]
    exact ⟨⟨(ys i).entry.complete,(ys i).entry.answer⟩,(ys i).side⟩)
  have yb := rankBound yl hy' (supporting.filter (fun a => ¬canonical a)) (fun i => by
    simp only [supporting,rulers,mem_filter,mem_univ,true_and]
    exact ⟨⟨(yl i).entry.complete,(yl i).entry.answer⟩,(yl i).side⟩)
  have na := rankBound ns hn (rejected.filter canonical) (fun i => by
    simp only [rejected,rulers,mem_filter,mem_univ,true_and]
    exact ⟨⟨(ns i).entry.complete,(ns i).entry.answer⟩,(ns i).side⟩)
  have nb := rankBound nl hn' (rejected.filter (fun a => ¬canonical a)) (fun i => by
    simp only [rejected,rulers,mem_filter,mem_univ,true_and]
    exact ⟨⟨(nl i).entry.complete,(nl i).entry.answer⟩,(nl i).side⟩)
  have ysides := card_filter_add_card_filter_not (s:=supporting) canonical
  have nsides := card_filter_add_card_filter_not (s:=rejected) canonical
  have combine : supporting.card+rejected.card=rulers.card :=
    card_filter_add_card_filter_not (s:=rulers) HasGraph
  change supporting.card=2*p ∧ (supporting.filter canonical).card=p
  omega

#print axioms classify
#print axioms positive
#print axioms negative
end Graceful15.LabelSets
