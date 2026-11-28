import Minimum

/-! The definition of gracefulness using the actual unordered edges of a simple graph. -/
namespace Graceful15
open SimpleGraph

def edgeLength {V : Type*} {m : ℕ} (f : V → Fin (m+1)) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => Nat.dist (f x).val (f y).val, fun _ _ => Nat.dist_comm _ _⟩

/-- A graceful labeling hits each positive length once on the unordered edge set. -/
def GracefulOn {V : Type*} {m : ℕ} (G : SimpleGraph V) (f : V → Fin (m+1)) : Prop :=
  Function.Injective f ∧ ∀ d : ℕ, 0<d → d≤m → ∃! e : G.edgeSet, edgeLength f e.val=d

private theorem ordered_ends {v : ℕ} {G : SimpleGraph (Fin v)} (e : G.edgeSet) :
    ∃ p : Fin v × Fin v, p.1<p.2 ∧ s(p.1,p.2)=e.val := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective a
  have adj : G.Adj x y := ha
  rcases lt_or_gt_of_ne adj.ne with xy|yx
  · exact ⟨(x,y),xy,rfl⟩
  · exact ⟨(y,x),yx,Sym2.eq_swap⟩

private theorem same_ordered_ends {v : ℕ} {i j x y : Fin v} (ij : i<j) (xy : x<y)
    (h : s(i,j)=s(x,y)) : (i,j)=(x,y) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact False.elim (lt_asymm ij xy)

theorem gracefulOn_iff_ordered {v m : ℕ} (G : SimpleGraph (Fin v)) (f : Fin v → Fin (m+1)) :
    GracefulOn G f ↔ Function.Injective f ∧
      ∀ d : ℕ, 0<d → d≤m → ∃! p : Fin v × Fin v,
        p.1<p.2 ∧ G.Adj p.1 p.2 ∧ Nat.dist (f p.1).val (f p.2).val=d := by
  constructor
  · rintro ⟨inj,lengths⟩
    refine ⟨inj,fun d hp hb => ?_⟩
    obtain ⟨e,he,unique⟩ := lengths d hp hb
    obtain ⟨⟨i,j⟩,ij,ends⟩ := ordered_ends e
    have adj : G.Adj i j := by
      change s(i,j)∈G.edgeSet
      rw [ends]
      exact e.property
    have length : Nat.dist (f i).val (f j).val=d := by
      change edgeLength f s(i,j)=d
      rw [ends]
      exact he
    refine ⟨(i,j),⟨ij,adj,length⟩,?_⟩
    rintro ⟨x,y⟩ ⟨xy,g,eq⟩
    have same := unique ⟨s(x,y),g⟩ eq
    exact same_ordered_ends xy ij ((congrArg Subtype.val same).trans ends.symm)
  · rintro ⟨inj,lengths⟩
    refine ⟨inj,fun d hp hb => ?_⟩
    obtain ⟨⟨i,j⟩,⟨ij,adj,length⟩,unique⟩ := lengths d hp hb
    refine ⟨⟨s(i,j),adj⟩,length,?_⟩
    intro other hlength
    obtain ⟨⟨x,y⟩,xy,ends⟩ := ordered_ends other
    have adj' : G.Adj x y := by
      change s(x,y)∈G.edgeSet
      rw [ends]
      exact other.property
    have len' : Nat.dist (f x).val (f y).val=d := by
      change edgeLength f s(x,y)=d
      rwa [ends]
    have eq := unique (x,y) ⟨xy,adj',len'⟩
    apply Subtype.ext
    exact ends.symm.trans (congrArg (fun p : Fin v × Fin v => s(p.1,p.2)) eq)

private theorem edgeLength_map {V W : Type*} {m : ℕ} (f : W → Fin (m+1)) (g : V → W)
    (e : Sym2 V) : edgeLength (f ∘ g) e=edgeLength f (e.map g) := by
  induction e using Sym2.inductionOn with
  | _ x y => rfl

theorem GracefulOn.pullback {V W : Type*} {m : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {f : W → Fin (m+1)} (h : GracefulOn H f) : GracefulOn G (f ∘ e) := by
  refine ⟨h.1.comp e.injective,fun d hp hb => ?_⟩
  let t := e.mapEdgeSet
  have lengths (a : G.edgeSet) : edgeLength (f ∘ e) a.val=edgeLength f (t a).val :=
    edgeLength_map f e a.val
  obtain ⟨a,ha,unique⟩ := h.2 d hp hb
  refine ⟨t.symm a,?_,?_⟩
  · change edgeLength (f ∘ e) (t.symm a).val=d
    rwa [lengths,t.apply_symm_apply]
  · intro b hb'
    apply t.injective
    rw [t.apply_symm_apply]
    exact unique _ ((lengths b).symm.trans hb')

/-- Arbitrarily named vertices and unordered edges give an edge count in the formal size set. -/
theorem size_of_gracefulOn {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Fin (G.edgeFinset.card+1)) (reg : G.IsRegularOfDegree 15) (grace : GracefulOn G f) :
    G.edgeFinset.card∈Sizes := by
  classical
  let H := G.overFin (n := Fintype.card V) rfl
  let e : H ≃g G := (G.overFinIso rfl).symm
  obtain ⟨injective,lengths⟩ := (gracefulOn_iff_ordered H (f ∘ e)).mp (grace.pullback e)
  refine ⟨Fintype.card V,Fintype.card_pos,H,inferInstance,f ∘ e,injective,e.card_edgeFinset_eq,?_,lengths⟩
  intro v
  exact (e.degree_eq v).symm.trans (reg (e v))

theorem unordered_witness :
    ∃ (G : SimpleGraph (Fin 24)) (_ : DecidableRel G.Adj) (f : Fin 24 → Fin 181),
      G.edgeFinset.card=180 ∧ G.IsRegularOfDegree 15 ∧ GracefulOn G f := by
  obtain ⟨G,inst,f,inj,count,reg,lengths⟩ := exists_graceful_regular_graph
  exact ⟨G,inst,f,count,reg,(gracefulOn_iff_ordered G f).mpr ⟨inj,lengths⟩⟩

#print axioms size_of_gracefulOn
#print axioms unordered_witness
end Graceful15
