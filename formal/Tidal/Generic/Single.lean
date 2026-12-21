import Tidal.Generic.Law
import Tidal.Window.Frequency

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Generic
noncomputable section
open scoped NNReal

open Real Turn Pulse Letter BianchiIX
open scoped Classical
variable {A C x : ℝ}

/-- The marginal law of a single radial record does not require
realizing a second logbook on the same initial slice. -/
theorem Standard.marginal (h : Standard x) (b : Logbook A C x) : Marginal b := by
  obtain ⟨y,p⟩ := h.exists_pair
  have hr := p.continuous
  refine ⟨b.finite_lifetime,fun i => ?_,?_,fun u hu => ?_,?_,fun k w => ?_,
    p.uniform b,fun _ ht => b.speed ht p.left.moving (mem_singleton _),fun _ => b.future p.left⟩
  · simpa only [if_true] using diagonal_frequency b h.diagonal b i i
  · have hv := hr.same (Ranks.exact_phase x) (Ranks.exact_phase x) Ranks.all_matched Ranks.successive
    have he := successive b
    unfold Letter.sequence at he
    rwa [average_eq _ he he,Ranks.successive_prob] at hv
  · have he (i) : (Ranks.excursion hu).test (fun j => b.reading (i+j)) ↔ b.above u i := by
      simp only [Ranks.excursion,Fin.val_zero,Nat.add_zero,b.height,Logbook.above]
    have hv := hr.same b.follows b.follows Ranks.all_matched (Ranks.excursion hu)
    rwa [average_eq _ he he,Ranks.excursion_prob] at hv
  · have hv := hr.same (Ranks.exact_phase x) (Ranks.exact_phase x) Ranks.all_matched Ranks.strong
    have he := strong b hr.valid.1
    unfold Letter.sequence at he
    rw [average_eq _ he he,Ranks.strong_prob] at hv
    exact replace_together b.pick b.pick hv
  simpa only [Entropy.diagonal,if_true] using p.original b b w w

end
end Tidal.Generic
