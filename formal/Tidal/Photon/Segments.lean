import Tidal.Photon.Maps

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {s d : ℝ → ℝ} {u : unitInterval} {X : Film}

/-- Over any closed optical segment the same smooth Hamiltonian suffices.
The first background component vanishes identically in the null case. -/
structure Segment (o : Orbit) (c l a : ℝ) (u : unitInterval) where
  data : Trajectory Background
  null : a = 0 → ∀ v, data v 0 = 0
  solves : ∀ X : Film, (a,X) ∈ tracks o c l → X 0 ∈ alive a →
    (data 1,X u) ∈ regular → ∃ Y, Solves data regular field (X 0) Y ∧ Y 1 = X u

theorem field_time (h : Travel o l) (c a t : ℝ) (hb : 0 < b) (z : Space) :
    tick o l t • field (sky o c l a t,z) =
      (o.R t / b) • field (sky o c b a t,z) := by
  have he (d : ℝ) : (sky o c d a t) 9 = d := rfl
  simp only [field,smul_smul,← mul_div_assoc,he,tick_mul h,div_mul_cancel₀ _ hb.ne']
  simp only [numerator,square,Optical.transverse,Optical.impulse,Optical.first,Optical.second,
    Optical.residual,twist,connection,height,sky,weight,profile,Matrix.cons_val]

theorem follow (h : Travel o l) (hx : (a,X) ∈ tracks o c l) (hz : X 0 ∈ alive a)
    (j : Schedule s d) (hb : 0 < b) :
    Runs (sky o c b a ∘ s) (speed o b s d) regular field (X 0) (atDial o l X ∘ s) := by
  have hs : ContinuousOn s (Ici 0) :=
    fun t ht => (j.derivative t ht).continuousAt.continuousWithinAt
  refine ⟨by rw [Function.comp_apply,j.zero,begin_at h],
    ((runs h hx hz).continuous.comp hs (fun v hv => j.arrives v hv)),
    fun t ht => bright (h.zero.le.trans (j.arrives t ht)) c b (at_live h hx hz (s t)),?_⟩
  intro t ht
  have hh := (rate h hx hz (j.arrives t ht)).scomp t
    (j.derivative t ht).hasDerivWithinAt (show MapsTo s (Ici 0) (Ici 0) from fun v hv => j.arrives v hv)
  rw [field_time h _ _ _ hb,smul_smul] at hh
  exact hh.mono (Ici_subset_Ici.mpr ht)

end
end Tidal.Photon
