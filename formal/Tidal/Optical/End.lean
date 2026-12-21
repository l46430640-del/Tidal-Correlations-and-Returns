import Tidal.Optical.Profile

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

theorem continuous_profile (ht : o.a ≤ t) (c : ℝ) {l : ℝ → ℝ} (hl : ContinuousAt l t) :
    ContinuousAt (fun s => profile o c s (l s)) t := by
  have hf := o.flow t ht
  have hd : ContinuousAt (meanA o c) t := by
    have hh := ((dA₁ ht c 0).continuousAt.sub (dwave ht).continuousAt)
    exact hh.congr (.of_forall fun s => by simp [A₁])
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact hf.hR.continuousAt
  · exact hf.hR.continuousAt.mul hf.hs.cosh.continuousAt
  · exact hf.hR.continuousAt.mul hf.hs.sinh.continuousAt
  · exact hf.hp.continuousAt
  · exact continuousAt_const.add
      (continuousAt_const.mul ((o.dh ht).continuousAt.sub continuousAt_const))
  · exact hf.hφ.continuousAt
  · exact hd
  · exact (dwave ht).continuousAt
  · exact (dA₂ ht).continuousAt
  exact hl

def last (g : FinalGauge o c) (l : ℝ) : Background :=
  ![0,0,0,0,polar o c,0,g.dc,g.wave,2*o.n o.a,l]

theorem limits (o : Orbit) :
    Tendsto (fun s => (back o s).C) atTop (𝓝 0) ∧ Tendsto o.j atTop (𝓝 0) ∧
      Tendsto o.p atTop (𝓝 0) ∧ Tendsto o.φ atTop (𝓝 0) := by
  have he := (vanishes_R o).add o.h_zero
  rw [zero_add] at he
  have hg := o.h_zero.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hg
  have hw := o.h_zero.neg
  rw [neg_zero] at hw
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hw o.h_zero ?_ ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hw o.h_zero ?_ ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_⟩
  all_goals filter_upwards [eventually_ge_atTop o.a] with u hu
  · exact (C_pos (back_good hu)).le
  · exact C_upper hu
  · exact (abs_le.mp (o.j_lt hu).le).1
  · exact (abs_le.mp (o.j_lt hu).le).2
  · exact (abs_le.mp (o.p_lt hu).le).1
  · exact (abs_le.mp (o.p_lt hu).le).2
  · exact (o.φpos hu).le
  exact (sqrt_le_iff.mp (phi_le hu)).2

theorem profile_limit (g : FinalGauge o c) (l : ℝ) :
    Tendsto (fun s => profile o c s l) atTop (𝓝 (last g l)) := by
  obtain ⟨hC,hj,hp,hφ⟩ := limits o
  have hQ := ((o.h_zero.sub_const (o.h o.a)).const_mul 2).const_add c
  have hA := ((lapse_limit o).const_sub (o.n o.a)).const_mul 2
  rw [sub_zero] at hA
  rw [show c+2*(0-o.h o.a) = polar o c by unfold polar; ring] at hQ
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact vanishes_R o
  · exact hC
  · exact hj
  · exact hp
  · exact hQ
  · exact hφ
  · exact g.mean_end
  · exact g.wave_end
  · exact hA
  exact tendsto_const_nhds

def mechanical (g : FinalGauge o c) (z : Space) :=
  z.1.2 1 - g.first (z.1.2 0)*z.1.1 0 - 2*o.n o.a*z.1.1 1

theorem regular_iff (g : FinalGauge o c) (l : ℝ) (z : Space) :
    (last g l,z) ∈ regular ↔ mechanical g z ≠ 0 := by
  change 0 < (mechanical g z)^2 + 0 * _ ↔ _
  rw [zero_mul,add_zero,sq_pos_iff]

end
end Tidal.Optical
