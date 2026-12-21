import Tidal.Horizon.Dependence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Horizon
noncomputable section
open scoped NNReal

open Real Weaver
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {A B a b t s x y w z v P L : ℝ} {p : Point}
  {K : Set Point} {D : Point → ι → ℝ} {r c τ σ l : ℝ → ℝ}
variable {d : ℝ} {u v₀ : ℝ → ℝ}

structure Remaining (r c : ℝ → ℝ) : Prop where
  positive : ∀ t, 0 < c t
  deriv : ∀ t, HasDerivAt r (-c t) t
  limit : Tendsto r atTop (𝓝 0)

def reach (c : ℝ → ℝ) (A t : ℝ) := (∫ u in Ioi A, c u) - ∫ u in A..t, c u

theorem remaining (hc : Continuous c) (hp : ∀ t, 0 < c t) (hi : IntegrableOn c (Ioi A)) :
    Remaining (reach c A) c := by
  refine ⟨hp,fun t => ?_,?_⟩
  · exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable A t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_sub _
  simpa only [sub_self] using! (intervalIntegral_tendsto_integral_Ioi A hi
    (tendsto_id (α := ℝ))).const_sub (∫ u in Ioi A, c u)

theorem residual (hi : IntegrableOn c (Ioi A)) (ht : A ≤ t) :
    reach c A t = ∫ u in Ioi t, c u := by
  rw [reach,← intervalIntegral.integral_Ioi_sub_Ioi hi ht,sub_sub_cancel]

theorem exponential (hd : 0 < d) :
    Remaining (fun t => d*exp (-t)) (fun t => d*exp (-t)) := by
  refine ⟨fun _ => by positivity,fun s => ?_,?_⟩
  · apply (((hasDerivAt_id' s).neg.exp).const_mul d).congr_deriv
    simp
  simpa using! tendsto_exp_neg_atTop_nhds_zero.const_mul d

namespace Remaining
variable (h : Remaining r c)
include h

theorem dec : StrictAnti r :=
  strictAnti_of_deriv_neg fun s => by rw [(h.deriv s).deriv]; exact neg_neg_of_pos (h.positive s)

theorem pos (s : ℝ) : 0 < r s := by
  apply lt_of_le_of_lt _ (h.dec (show s < s+1 by linarith))
  exact le_of_tendsto h.limit ((eventually_ge_atTop (s+1)).mono fun _ ht => h.dec.antitone ht)

theorem scale (hd : 0 < d) :
    Remaining (fun s => d*r s) (fun s => d*c s) :=
  ⟨fun s => mul_pos hd (h.positive s),fun s =>
    ((h.deriv s).const_mul d).congr_deriv (mul_neg ..),by simpa using! h.limit.const_mul d⟩

theorem forward (A B L : ℝ) : Shrinks A B (fun t => L+r t) c :=
  ⟨fun t _ => (h.deriv t).const_add _,fun t _ => h.positive t⟩

theorem backward (A B L : ℝ) :
    Shrinks (-B) (-A) (fun t => L-r (-t)) (fun t => c (-t)) := by
  refine ⟨fun t _ => ?_,fun _ _ => h.positive _⟩
  apply (((h.deriv (-t)).comp t (hasDerivAt_id' t).neg).const_sub L).congr_deriv
  simp

end Remaining

theorem forwards (A B : ℝ) : Timing A B id (fun _ => 1) :=
  ⟨continuousOn_const,fun _ _ => hasDerivAt_id _⟩

theorem backwards (A B : ℝ) : Timing (-B) (-A) (fun t => -t) (fun _ => -1) :=
  ⟨continuousOn_const,fun _ _ => (hasDerivAt_id' _).neg⟩

end
end Tidal.Horizon
