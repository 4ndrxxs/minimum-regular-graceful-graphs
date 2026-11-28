import Exhaustive
import rounds.CohortH

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 8192

namespace Graceful15.FormalSearch
namespace BitTree

theorem all_150_prefixes : CohortH.total.mask = 2^((4:Nat)^6)-1 := by decide +kernel

theorem no_realization_20_150 : ¬ Nonempty (Realization 20 150 15) :=
  @no_realization_of_full_cover 20 150 15 6 (by decide) CohortH.total all_150_prefixes

end BitTree

theorem no_graceful_regular_20_150 (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (f : Fin 20 → Mark 150) (hinj : Function.Injective f) (hreg : G.IsRegularOfDegree 15)
    (hgrace : ∀ d : Nat, 0 < d → d ≤ 150 →
      ∃! p : Fin 20 × Fin 20, p.1 < p.2 ∧ G.Adj p.1 p.2 ∧
        Nat.dist (f p.1).val (f p.2).val = d) : False :=
  BitTree.no_realization_20_150 (realization_of_graph G f hinj hreg hgrace)

#print axioms BitTree.no_realization_20_150
#print axioms no_graceful_regular_20_150

end Graceful15.FormalSearch
