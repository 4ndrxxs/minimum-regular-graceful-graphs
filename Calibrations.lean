import Minimum

/-! Integer Gram bounds for complete rulers. Two ordered pairs are required for
each positive distance. Summing squared projections bounds their total weight. -/

namespace Graceful15.Calibrations

private theorem ruler_bound {n m : ℕ} (u v : Fin (m+1) → ℤ) (cap : ℤ) (w : ℕ → ℤ)
    (gram : ∀ a b, 0 ≤ w (Nat.dist a.val b.val) ∧
      w (Nat.dist a.val b.val) ≤ cap - u a * u b - v a * v b)
    (ruler : CompleteRuler n m) : (2 : ℤ) * (∑ i : Fin m, w (i.val+1)) ≤ (n:ℤ)^2 * cap := by
  classical
  obtain ⟨f, _, cover⟩ := ruler
  have orient (d : Fin m) : ∃ p : Fin n × Fin n,
      (f p.1).val < (f p.2).val ∧ Nat.dist (f p.1).val (f p.2).val = d.val+1 := by
    obtain ⟨i,j,h⟩ := cover (d.val+1) (by omega) (by omega)
    by_cases hij : (f i).val < (f j).val
    · exact ⟨(i,j),hij,h⟩
    · refine ⟨(j,i), ?_, (Nat.dist_comm _ _).trans h⟩
      change (f j).val < (f i).val
      unfold Nat.dist at h
      omega
  choose rep hrep using orient
  let pick (z : Fin m × Bool) := if z.2 then (rep z.1).swap else rep z.1
  let gap (p : Fin n × Fin n) := Nat.dist (f p.1).val (f p.2).val
  have realized (z : Fin m × Bool) : gap (pick z) = z.1.val+1 := by
    obtain ⟨d,t⟩ := z
    cases t
    · exact (hrep d).2
    · exact (Nat.dist_comm _ _).trans (hrep d).2
  have hinj : Function.Injective pick := by
    rintro ⟨a,s⟩ ⟨b,t⟩ h
    have hd := (realized (a,s)).symm.trans ((congrArg gap h).trans (realized (b,t)))
    have he : a = b := Fin.ext (by simpa using hd)
    subst b
    have hdiff : (rep a).1 ≠ (rep a).2 := fun he => (ne_of_lt (hrep a).1) (congrArg (fun i => (f i).val) he)
    cases s <;> cases t
    · rfl
    · exact False.elim (hdiff (congrArg Prod.fst h))
    · exact False.elim (hdiff (congrArg Prod.fst h).symm)
    · rfl
  have lower : (2 : ℤ) * (∑ d : Fin m, w (d.val+1)) ≤ ∑ p : Fin n × Fin n, w (gap p) := by
    calc
      _ = ∑ z : Fin m × Bool, w (z.1.val+1) := by
        simp [Fintype.sum_prod_type, two_mul, Finset.sum_add_distrib]
      _ = ∑ z : Fin m × Bool, w (gap (pick z)) := by simp only [realized]
      _ = ∑ p ∈ Finset.univ.image pick, w (gap p) := by
        rw [Finset.sum_image (fun _ _ _ _ he => hinj he)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p _ _ => (gram (f p.1) (f p.2)).1)
  have square (g : Fin n → ℤ) : (∑ p : Fin n × Fin n, g p.1 * g p.2) = (∑ i, g i)^2 := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  have upper : (∑ p : Fin n × Fin n, w (gap p)) ≤
      (n:ℤ)^2 * cap - (∑ i, u (f i))^2 - (∑ i, v (f i))^2 := by
    calc
      _ ≤ ∑ p : Fin n × Fin n, (cap - u (f p.1) * u (f p.2) - v (f p.1) * v (f p.2)) :=
        Finset.sum_le_sum (fun p _ => (gram (f p.1) (f p.2)).2)
      _ = _ := by
        simp only [Finset.sum_sub_distrib, square (fun i => u (f i)), square (fun i => v (f i)),
          Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, pow_two]
  nlinarith [sq_nonneg (∑ i, u (f i)), sq_nonneg (∑ i, v (f i))]

/- A quarter-period table defines integer vectors (wave(t), wave(t+3q)).
No trigonometric identity or estimate is required by the proof. -/
private def wave (q : ℕ) (quarter : Array ℤ) (x : ℕ) : ℤ :=
  let t := x % (4*q)
  if t ≤ q then quarter[t]?.getD 0
  else if t ≤ 2*q then -(quarter[2*q-t]?.getD 0)
  else if t ≤ 3*q then -(quarter[t-2*q]?.getD 0)
  else quarter[4*q-t]?.getD 0

private def weight (q : ℕ) (a : Array ℤ) (d : ℕ) : ℤ := max 0 (998000 - 1000 * wave q a d)

private theorem calibration_excludes (n m q : ℕ) (a : Array ℤ)
    (h : ∀ x y : Fin (m+1), 0 ≤ weight q a (Nat.dist x.val y.val) ∧
      weight q a (Nat.dist x.val y.val) ≤ 1002000 - wave q a x.val * wave q a y.val -
        wave q a (x.val+3*q) * wave q a (y.val+3*q))
    (hs : (n:ℤ)^2 * 1002000 < 2 * ∑ d : Fin m, weight q a (d.val+1)) : ¬ CompleteRuler n m := by
  intro hr
  exact (not_le_of_gt hs) (ruler_bound (fun i => wave q a i.val) (fun i => wave q a (i.val+3*q))
    1002000 (weight q a) h hr)

private def quarter42 : Array ℤ := #[
  1000,999,997,994,989,983,975,966,956,944,931,917,901,884,866,847,826,805,782,758,
  733,707,680,652,623,594,563,532,500,467,434,400,365,330,295,259,223,186,149,112,75,37,0]
private def quarter47 : Array ℤ := #[
  1000,999,998,995,991,986,980,973,964,955,945,933,921,907,893,877,860,843,824,805,
  785,764,742,719,695,671,646,620,593,566,538,510,481,451,421,390,359,328,296,264,
  232,199,166,133,100,67,33,0]

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

/-- Sixteen marks cannot span all distances from one through 120. -/
theorem noRuler120 : ¬ CompleteRuler 16 120 := by
  apply calibration_excludes 16 120 42 quarter42 <;> decide +kernel

/-- Eighteen marks cannot span all distances from one through 135. -/
theorem noRuler135 : ¬ CompleteRuler 18 135 := by
  apply calibration_excludes 18 135 47 quarter47 <;> decide +kernel

#print axioms noRuler120
#print axioms noRuler135

end Graceful15.Calibrations
