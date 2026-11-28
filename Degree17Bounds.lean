import Degree17
import Calibrations

/-! Integer Gram calibrations for the first two smaller orders at degree 17. -/
namespace Graceful17
open Graceful15 Calibrations

private def quarter : Array ℤ := #[
  1000, 1000, 998, 996, 993, 990, 985, 980, 974, 967, 959, 951, 942, 932,
  921, 910, 897, 884, 871, 856, 841, 825, 809, 792, 774, 756, 737, 717,
  697, 676, 655, 633, 611, 588, 564, 541, 516, 492, 467, 441, 415, 389,
  363, 336, 309, 282, 254, 226, 199, 171, 142, 114, 86, 57, 29, 0]

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option Elab.async false

private theorem row0 : WaveBlock 170 55 quarter 0 := by decide +kernel
private theorem row1 : WaveBlock 170 55 quarter 1 := by decide +kernel
private theorem row2 : WaveBlock 170 55 quarter 2 := by decide +kernel
private theorem row3 : WaveBlock 170 55 quarter 3 := by decide +kernel
private theorem row4 : WaveBlock 170 55 quarter 4 := by decide +kernel
private theorem row5 : WaveBlock 170 55 quarter 5 := by decide +kernel
private theorem row6 : WaveBlock 170 55 quarter 6 := by decide +kernel
private theorem row7 : WaveBlock 170 55 quarter 7 := by decide +kernel
private theorem row8 : WaveBlock 170 55 quarter 8 := by decide +kernel
private theorem row9 : WaveBlock 170 55 quarter 9 := by decide +kernel
private theorem row10 : WaveBlock 170 55 quarter 10 := by decide +kernel
private theorem row11 : WaveBlock 170 55 quarter 11 := by decide +kernel
private theorem row12 : WaveBlock 170 55 quarter 12 := by decide +kernel
private theorem row13 : WaveBlock 170 55 quarter 13 := by decide +kernel
private theorem row14 : WaveBlock 170 55 quarter 14 := by decide +kernel
private theorem row15 : WaveBlock 170 55 quarter 15 := by decide +kernel
private theorem row16 : WaveBlock 170 55 quarter 16 := by decide +kernel
private theorem row17 : WaveBlock 170 55 quarter 17 := by decide +kernel
private theorem row18 : WaveBlock 170 55 quarter 18 := by decide +kernel
private theorem row19 : WaveBlock 170 55 quarter 19 := by decide +kernel
private theorem row20 : WaveBlock 170 55 quarter 20 := by decide +kernel
private theorem row21 : WaveBlock 170 55 quarter 21 := by decide +kernel

private theorem rows (j : Fin 22) : WaveBlock 170 55 quarter j.val := by
  fin_cases j <;> first
    | exact row0
    | exact row1
    | exact row2
    | exact row3
    | exact row4
    | exact row5
    | exact row6
    | exact row7
    | exact row8
    | exact row9
    | exact row10
    | exact row11
    | exact row12
    | exact row13
    | exact row14
    | exact row15
    | exact row16
    | exact row17
    | exact row18
    | exact row19
    | exact row20
    | exact row21

theorem noRuler153 : ¬ CompleteRuler 18 153 := by
  apply excludes_of_wave_blocks quarter (by decide : 153≤170) (by decide : 170+1≤8*22) rows
  decide +kernel

theorem noRuler170 : ¬ CompleteRuler 20 170 := by
  apply excludes_of_wave_blocks quarter (by decide : 170≤170) (by decide : 170+1≤8*22) rows
  decide +kernel

/-- The smaller graph sizes still possible after the integer calibrations are 187 and 204. -/
theorem small_size_cases {m : ℕ} (hm : m∈Graceful17.Sizes) (small : m<221) : m=187 ∨ m=204 := by
  obtain ⟨n,order,handshake,ruler⟩ := Graceful17.ruler_of_size hm
  have cases : (n=18 ∧ m=153) ∨ (n=20 ∧ m=170) ∨ m=187 ∨ m=204 := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|rest
  · exact (noRuler153 ruler).elim
  · exact (noRuler170 ruler).elim
  · exact rest

theorem minimum_of_two_ruler_exclusions
    (h187 : ¬ CompleteRuler 22 187) (h204 : ¬ CompleteRuler 24 204) : IsLeast Graceful17.Sizes 221 :=
  Graceful17.minimum_of_ruler_exclusions noRuler153 noRuler170 h187 h204

#print axioms noRuler153
#print axioms noRuler170
#print axioms small_size_cases
#print axioms minimum_of_two_ruler_exclusions
end Graceful17

