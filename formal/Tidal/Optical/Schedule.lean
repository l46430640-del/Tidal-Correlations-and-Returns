import Tidal.Optical.Phase
import Tidal.Optical.End
import Tidal.Optical.Derivative

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

/-- Parametrize any nontrivial finite segment, or the entire half-line,
then use the fraction of transverse light travel as a common clock. -/
structure Schedule (s d : ℝ → ℝ) : Prop where
  zero : s 0 = 0
  arrives : ∀ t ≥ 0, 0 ≤ s t
  derivative : ∀ t ≥ 0, HasDerivAt s (d t) t
  continuous : ContinuousOn d (Ici 0)
  positive : ∀ t ≥ 0, 0 < d t

def fraction (o : Orbit) (l : ℝ) (s : ℝ → ℝ) (t : ℝ) := horizon o (s t) / l
def speed (o : Orbit) (l : ℝ) (s d : ℝ → ℝ) (t : ℝ) := d t * (o.R (s t) / l)

variable {s d : ℝ → ℝ} {l : ℝ} (h0 : o.a = 0) (j : Schedule s d) (hl : 0 < l)

include h0 j hl

theorem clock (he : Tendsto (horizon o ∘ s) atTop (𝓝 l)) :
    Clock (fraction o l s) (speed o l s d) := by
  refine ⟨by simp [fraction,j.zero,horizon,primitive],?_,?_,?_,?_⟩
  · have hv := he.div_const l
    rw [div_self hl.ne'] at hv
    exact hv
  · intro t ht
    exact mul_pos (j.positive t ht) (div_pos (o.rpos (h0.le.trans (j.arrives t ht))) hl)
  · apply j.continuous.mul
    intro t ht
    exact (((o.flow _ (h0.le.trans (j.arrives t ht))).hR.continuousAt.comp
      (j.derivative t ht).continuousAt).div_const l).continuousWithinAt
  intro t ht
  exact ((dhorizon h0 (j.arrives t ht)).div_const l).scomp t (j.derivative t ht)

theorem evolution (c : ℝ) :
    Evolution form (fun t => profile o c (s t) l) (speed o l s d) regular energy field
      (fun z => phase o c z ∘ s) (fun z => time o c z ∘ s) := by
  have hr (t) : o.R (s t) / l * l = o.R (s t) := div_mul_cancel₀ _ hl.ne'
  have hp (z t) (ht : 0 ≤ t) := (dphase h0 (j.arrives t ht) c z (hr t)).scomp t (j.derivative t ht)
  have ha (z t) (ht : 0 ≤ t) := (dtime h0 (j.arrives t ht) c z (hr t)).scomp t (j.derivative t ht)
  refine ⟨canonical,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact ((continuous_profile (h0.le.trans (j.arrives t ht)) c
      (continuousAt_const (y := l))).comp (j.derivative t ht).continuousAt).continuousWithinAt
  · intro z
    refine ⟨by rw [Function.comp_apply,j.zero,launched h0],
      fun t ht => (hp z t ht).continuousAt.continuousWithinAt,
      fun t ht => inside h0 (j.arrives t ht) c l z,?_⟩
    intro t ht
    rw [speed,← smul_smul]
    exact (hp z t ht).hasDerivWithinAt
  · intro z
    simp [time,proper,j.zero,primitive]
  · exact fun z t ht => (ha z t ht).continuousAt.continuousWithinAt
  intro z t ht
  rw [speed,← smul_smul]
  exact (ha z t ht).hasDerivWithinAt

omit h0 j hl in
theorem strict (h0 : o.a = 0) : StrictMonoOn (horizon o) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ ht => (dhorizon h0 ht).continuousAt.continuousWithinAt
  intro t ht
  have hs := interior_subset ht
  rw [(dhorizon h0 hs).deriv]
  exact o.rpos (h0.le.trans hs)

end
end Tidal.Optical
