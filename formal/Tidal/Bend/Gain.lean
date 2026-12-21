import Tidal.Bend.Control

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

variable {μ : Plane}

def separated (g : FinalGauge o c) (d : ℝ) (μ : Plane) (t : ℝ) :=
  ∀ x, d*o.h t ≤ |μ 1-shear o c t x*μ 0| ∧
      d*mean g t ≤ |2*o.n t*(μ 1-Scattering.offset o c*μ 0)-μ 0*g.memory t x|

theorem separated_tail (g : FinalGauge o c) (hμ : μ ≠ 0) :
    ∃ d > (0:ℝ), ∀ᶠ t in atTop, separated g d μ t := by
  apply charge g
  by_contra! he
  apply hμ
  ext i
  fin_cases i
  · exact he.1
  exact he.2

variable (h : Travel o l) (hx : (a,X) ∈ tracks o c l) (hz : X 0 ∈ alive a)
include h hx hz

theorem gain (hC : 0 ≤ C) (hc : ∀ᶠ t in atTop, Controlled g a t C (atDial o l X t)) :
    ∀ᶠ t in atTop, |momentum g l X t - mechanical g (X 1)| ≤
      9/4*C*(l-horizon o t)*mean g t := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp (hc.and (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop s] with t ht
  have hw := weighted h g (mul_nonneg two_pos.le hC) (final_momentum h g X)
    (hs t ht).2.le fun u hu => by
      obtain ⟨hb,hu'⟩ := hs u (ht.trans hu)
      exact ⟨_,(velocities h hx hz g hu').2,force_le (h.zero.le.trans hu'.le)
        (at_live h hx hz u) hb⟩
  linarith only [hw]

theorem near (hμ : (X 0).1.1 = μ) (hd : 0 < d)
    (he : ∀ᶠ t in atTop, separated g d μ t)
    (hr : mechanical g (X 1) = 0) (hp : 0 < ε) :
    ∀ᶠ t in atTop, Controlled g a t (|μ 0| + a^2/d) (atDial o l X t) ∧
      band g t ≤ 3/d * frequency o c a t (atDial o l X t) ∧
      |momentum g l X t| ≤ ε*mean g t := by
  let K := |μ 0| + a^2/d
  have hu : ∀ᶠ t in atTop, Controlled g a t K (atDial o l X t) ∧
      d*(√(o.φ t)*o.h t) ≤ frequency o c a t (atDial o l X t) := by
    filter_upwards [he,Mild.quiet h 1,eventually_ge_atTop o.a] with t hb ht hs
    rw [one_mul] at ht
    have hl := at_live h hx hz t
    have hf := residual_lower (c := c) (d := d) hs hl (by
      rw [constant h hx t,hμ]
      exact (hb _).1)
    have hc := control g hs (ht.trans (o.n_lt hs).le) hl hd hf
    rw [constant h hx t,hμ] at hc
    exact ⟨hc,hf⟩
  have hw := gain h hx hz (by unfold K; positivity : 0 ≤ K) (hu.mono fun _ h' => h'.1)
  filter_upwards [he,hu,hw,short h (9/4*K) (lt_min (half_pos hd) hp),
    eventually_ge_atTop o.a] with t hb hv ht hs ht'
  rw [hr,sub_zero] at ht
  rw [le_min_iff] at hs
  have hm := (Memory.positive g ht').le
  refine ⟨hv.1,?_,ht.trans (mul_le_mul_of_nonneg_right hs.2 hm)⟩
  apply envelope_lower g ht' hd hv.2
  apply charge_lower g ht' (at_live h hx hz t) _ (ht.trans (mul_le_mul_of_nonneg_right hs.1 hm))
  rw [constant h hx t,hμ]
  exact (hb _).2

end
end Tidal.Bend
