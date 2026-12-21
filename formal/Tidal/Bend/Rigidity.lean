import Tidal.Bend.Compare
import Tidal.Bend.Gain

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

variable (h : Travel o l) (hx : (a,X) ∈ tracks o c l) (hy : (a,Y) ∈ tracks o c l)
  (he : X 1 = Y 1)
include h hx hy he

theorem same_charge (t : ℝ) : (atDial o l Y t).1.1 = (atDial o l X t).1.1 := by
  rw [constant h hx,constant h hy,all_momenta h hx 0 1,all_momenta h hy 0 1,he]

/-- At zero terminal mechanical momentum, every nonzero pair of
conserved momenta determines a single reduced history on a tail. -/
theorem rigidity (hμ : (X 1).1.1 ≠ 0) (hr : mechanical g (X 1) = 0) :
    ∀ᶠ t in atTop, angle o l X t = angle o l Y t ∧ momentum g l X t = momentum g l Y t := by
  let μ := (X 1).1.1
  have h1 : (X 0).1.1 = μ := all_momenta h hx 0 1
  have h2 : (Y 0).1.1 = μ := (all_momenta h hy 0 1).trans (by rw [← he])
  have hz : X 0 ∈ alive a := .inr (.inl (h1 ▸ hμ))
  have hw : Y 0 ∈ alive a := .inr (.inl (by rw [h2]; exact hμ))
  obtain ⟨d,hd,hs⟩ := separated_tail g hμ
  let C := |μ 0| + a^2/d
  have hc := near h hx hz h1 hd hs hr one_pos
  have hd' := near h hy hw h2 hd hs (by rwa [← he]) one_pos
  let x := fun t => angle o l X t - angle o l Y t
  let y := fun t => momentum g l X t - momentum g l Y t
  have h₁ : Tendsto x atTop (𝓝 0) := by
    have ht := (final_angle h X).sub (final_angle h Y)
    rw [he,sub_self] at ht
    exact ht
  have h₂ : Tendsto y atTop (𝓝 0) := by
    have ht := (final_momentum h g X).sub (final_momentum h g Y)
    rw [he,sub_self] at ht
    exact ht
  have hb : ∀ᶠ t in atTop, Memory.close g x y 2 t := by
    have hp := h₁.abs
    rw [abs_zero] at hp
    filter_upwards [hc,hd',hp.eventually_le_const two_pos] with t hu hv ht
    exact ⟨ht,(abs_sub _ _).trans (by linarith only [hu.2.2,hv.2.2])⟩
  have ht : ∀ᶠ t in atTop, Memory.step g x y (major C (3/d)) t := by
    filter_upwards [hc,hd',eventually_gt_atTop 0] with t hu hv ht U _ hU
    obtain ⟨h₃,h₄⟩ := velocities h hx hz g ht
    obtain ⟨h₅,h₆⟩ := velocities h hy hw g ht
    exact ⟨_,_,h₃.sub h₅,h₄.sub h₆,Bend.compare (h.zero.le.trans ht.le)
      (at_live h hx hz t) (at_live h hy hw t) (same_charge h hx hy he t)
      hu.1 hv.1 hu.2.1 hU.1 hU.2⟩
  simpa only [x,y,sub_eq_zero] using Memory.contract h
    (by unfold major C; positivity) two_pos.le h₁ h₂ ht hb

end
end Tidal.Bend
