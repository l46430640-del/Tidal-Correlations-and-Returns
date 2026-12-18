import Tidal.Guard.Sensitivity
import Tidal.Window.Frequency

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Tides Spectral Precision
open scoped Matrix Classical

/-- At positive lower frequency, a structured report in the guard ball
meets the relative tolerance but exceeds any fixed absolute tolerance. -/
theorem Actual.absoluteFails {A C x : ℝ} {g : Weaver.Metric} {b : Logbook A C x}
    (p : Actual g b) (f : Axes b) (law : Marginal b)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/100) (B : ℝ) :
    ∃ a > 0, Span.frequencyAtLeast (fun i => ∃ N : Mat, Tide N ∧ invariant N ≠ 0 ∧
      Guard.Accept (f.weyl g (b.beat i)) N u ∧
      B < ‖special N-f.signal g (b.beat i)‖ ∧
      ‖special N-f.signal g (b.beat i)‖ ≤ u*‖f.signal g (b.beat i)‖) a := by
  obtain ⟨c,hc,h⟩ := Guard.indexSensitivity (by positivity : 0 < u/10) (by linarith)
  let s := max 2 (B/c)
  have hs : 1 < s := one_lt_two.trans_le (le_max_left _ _)
  have hp : 0 < Ranks.tail s :=
    div_pos (log_pos (lt_add_of_pos_right _ (Ranks.decoded hs).1.1)) (log_pos one_lt_two)
  refine ⟨_,hp,Span.lower_density ?_ (law.excursions s hs)⟩
  filter_upwards [p.guard_digit f] with i hg hi
  have ht : Tide (f.weyl g (b.beat i)) := by
    rw [Logbook.beat,Function.comp_apply,f.at_age _ (b.bit_pos i).le]
    exact p.tide f (b.bit_pos i).le
  have hh := (p.encounters f (b.beat_in i)).1.mpr ⟨i,rfl⟩
  obtain ⟨N,hN,hI,hE,hS⟩ := h _ ht ⟨hh.1,.inr hh.2⟩
  rw [Cost.clearance,← mul_assoc] at hE
  refine ⟨N,hN,hI,hE,lt_trans ?_ hS,(hg.2 _ hu.le hu' _ hE).2⟩
  change B < c*‖f.signal g (b.beat i)‖
  rw [(p.magnitudes f i).2,mul_comm]
  exact (div_lt_iff₀ hc).mp ((le_max_right 2 (B/c)).trans_lt hi)

end
end Tidal.Letter
