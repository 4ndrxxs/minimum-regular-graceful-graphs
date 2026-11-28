import Model
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Integer and parity certificates for the choice of edges on a fixed ruler. -/
namespace Graceful15.FormalSearch.Catalogue
open Finset

/-- Sum a vertex weight over the two endpoints of each selected edge. -/
theorem endpoint_sum {n m k : ℕ} {T : Type*} [AddCommMonoid T]
    (s : Realization n m k) (w : Mark m → T) :
    ∑ d, (w (s.edge d).1 + w (s.edge d).2) = ∑ v ∈ s.marks, k • w v := by
  classical
  let term (d : Fin m) (v : Mark m) :=
    (if (s.edge d).1=v then w v else 0) + (if (s.edge d).2=v then w v else 0)
  have atEdge (d : Fin m) :
      ∑ v ∈ s.marks, term d v = w (s.edge d).1 + w (s.edge d).2 := by
    simp [term, sum_add_distrib, (s.endpoints d).1, (s.endpoints d).2]
  have atVertex (v : Mark m) (hv : v ∈ s.marks) : ∑ d, term d v = k • w v := by
    have form (d : Fin m) : term d v = if d ∈ incident s.edge v then w v else 0 := by
      have ne := (s.ordered d).ne
      by_cases h : (s.edge d).1 = v
      · have other : (s.edge d).2 ≠ v := fun e => ne (h.trans e.symm)
        simp [term, h, other]
      · by_cases other : (s.edge d).2 = v <;> simp [term, h, other]
    simp_rw [form]
    simpa [← sum_filter, incident] using congrArg (fun j : ℕ => j • w v) (s.degree v hv)
  calc
    _ = ∑ d, ∑ v ∈ s.marks, term d v := sum_congr rfl fun d _ => (atEdge d).symm
    _ = ∑ v ∈ s.marks, ∑ d, term d v := sum_comm
    _ = _ := sum_congr rfl atVertex

abbrev Label := Mark 180
abbrev Board := Finset Label
abbrev Rule := ℕ → ℕ → Bool

def Supports (A : Board) (rule : Rule) : Prop :=
  ∃ s : Realization 24 180 15, s.marks=A ∧ ∀ d, rule (d.val+1) (s.edge d).1.val=true

theorem chosen_gap {n m k} (s : Realization n m k) (d : Fin m) :
    (s.edge d).2.val-(s.edge d).1.val = d.val+1 := by
  have ord : (s.edge d).1.val ≤ (s.edge d).2.val := (s.ordered d).le
  simpa [Nat.dist_eq_sub_of_le ord] using s.weight d

/-- Each gap contributes at most its supplied upper bound for an integer weight. -/
theorem weight_excludes (A : Board) (rule : Rule) (w : Label → ℤ) (u : ℕ → ℤ)
    (each : ∀ x ∈ A, ∀ y ∈ A, x < y → rule (y.val-x.val) x.val=true →
      w x+w y≤u (y.val-x.val))
    (strict : (∑ d : Fin 180, u (d.val+1)) < 15 * ∑ x ∈ A, w x) : ¬ Supports A rule := by
  rintro ⟨s,ha,hr⟩
  have edge (d : Fin 180) : w (s.edge d).1+w (s.edge d).2≤u (d.val+1) := by
    have p := (s.endpoints d)
    rw [ha] at p
    have h := each _ p.1 _ p.2 (s.ordered d)
    rw [chosen_gap] at h
    exact h (hr d)
  have total := sum_le_sum (s:=univ) (fun d _ => edge d)
  rw [endpoint_sum,ha] at total
  simpa [nsmul_eq_mul, mul_sum] using (not_lt_of_ge total)
    (by simpa [nsmul_eq_mul, mul_sum] using strict)

/-- A common endpoint parity for each gap must agree with the parity of the total degree sum. -/
theorem parity_excludes (A : Board) (rule : Rule) (w : Label → ZMod 2) (u : ℕ → ZMod 2)
    (each : ∀ x ∈ A, ∀ y ∈ A, x < y → rule (y.val-x.val) x.val=true →
      w x+w y=u (y.val-x.val))
    (wrong : (∑ d : Fin 180, u (d.val+1)) ≠ ∑ x ∈ A, 15 • w x) : ¬ Supports A rule := by
  rintro ⟨s,ha,hr⟩
  have edge (d : Fin 180) : w (s.edge d).1+w (s.edge d).2=u (d.val+1) := by
    have p := s.endpoints d
    rw [ha] at p
    have h := each _ p.1 _ p.2 (s.ordered d)
    rw [chosen_gap] at h
    exact h (hr d)
  exact wrong ((sum_congr rfl (fun d _ => (edge d).symm)).trans (by rw [endpoint_sum,ha]))

def keepAt (rule : Rule) (d p : ℕ) : Rule := fun g a => rule g a && decide (g≠d ∨ a=p)
def dropAt (rule : Rule) (d p : ℕ) : Rule := fun g a => rule g a && decide (g≠d ∨ a≠p)

theorem split_excludes (A : Board) (rule : Rule) (d : Fin 180) (p : ℕ)
    (take : ¬ Supports A (keepAt rule (d.val+1) p))
    (discard : ¬ Supports A (dropAt rule (d.val+1) p)) : ¬ Supports A rule := by
  rintro ⟨s,ha,hr⟩
  by_cases picked : (s.edge d).1.val=p
  · apply take
    refine ⟨s,ha,fun j => ?_⟩
    simp only [keepAt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hr j, ?_⟩
    by_cases h : j=d
    · subst j
      exact Or.inr picked
    · have ne : j.val+1 ≠ d.val+1 := fun e => h (Fin.ext (by omega))
      exact Or.inl ne
  · apply discard
    refine ⟨s,ha,fun j => ?_⟩
    simp only [dropAt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hr j, ?_⟩
    by_cases h : j=d
    · subst j
      exact Or.inr picked
    · have ne : j.val+1 ≠ d.val+1 := fun e => h (Fin.ext (by omega))
      exact Or.inl ne

#print axioms endpoint_sum
#print axioms weight_excludes
#print axioms parity_excludes
#print axioms split_excludes
end Graceful15.FormalSearch.Catalogue
