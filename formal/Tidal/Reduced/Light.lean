import Tidal.Reduced.Radial
import Tidal.Horizon.Remaining
import Tidal.Impulse.Speed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Reduced
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {g G : World} {A B a b s t x y z P P' r v θ κ c : ℝ}
  {d e : Collar.Piece} {p : Point} {o : Turn.Orbit} {τ σ R V : ℝ → ℝ}
open Horizon
open Landing Collar
variable {u C H M : ℝ} {k : ℕ}

theorem time_mono (ha : o.a ≤ s) (ht : s ≤ t) (κ : ℝ) : clock o κ s ≤ clock o κ t :=
  add_le_add_left (o.T_le ha ht) _

theorem time_after (ha : o.a ≤ s) (ht : clock o κ s ≤ t) :
    ∃ u, s ≤ u ∧ clock o κ u = t := by
  obtain ⟨u,hu,he⟩ := o.time_after (x := t-κ) ha (le_sub_iff_add_le.mpr ht)
  exact ⟨u,hu,by rw [Landing.clock,he,sub_add_cancel]⟩

theorem times (ha : o.a ≤ s) (ht : u ∈ Icc (clock o κ s) (clock o κ t)) (hb : o.a ≤ t) :
    ∃ v ∈ Icc s t, clock o κ v = u := by
  obtain ⟨v,hv,rfl⟩ := time_after ha ht.1
  exact ⟨v,⟨hv,o.T_strict.le_iff_le (ha.trans hv) hb |>.mp (le_of_add_le_add_right ht.2)⟩,rfl⟩

theorem top (o : Turn.Orbit) (κ : ℝ) : Tendsto (clock o κ) atTop atTop :=
  tendsto_atTop.2 fun R => (o.T_atTop.eventually (eventually_ge_atTop (R-κ))).mono
    fun _ hs => sub_le_iff_le_add.mp hs

def rays (g : World) (t : ℝ) := AreaWave.a g.v (t,0)

theorem rays_cont (h : Solution P g) : Continuous (rays g) :=
  (sm_a h.driven).continuous.comp (continuous_id.prodMk continuous_const)

namespace Radial
variable (h : Radial o κ c θ P g)
include h

theorem speed_eq (ht : clock o κ o.a ≤ t) (x : ℝ) :
    AreaWave.a g.v (t,x) = rays g t := by
  obtain ⟨s,hs,rfl⟩ := time_after le_rfl ht
  exact (h.light hs x).trans (h.light hs 0).symm

theorem eventually (hr : Exposure.Regular o) :
    ∀ᶠ t in atTop, rays g t ≤ exp ((-1/2)*t) := by
  obtain ⟨C,hC⟩ := hr
  have he := o.T_atTop.eventually (Shadow.dominates (by norm_num : (0:ℝ)<1/2) 4
    (8*exp (-(κ/2))))
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((eventually_ge_atTop o.a).and (hC.and he))
  filter_upwards [eventually_ge_atTop (clock o κ u)] with v hv
  obtain ⟨t,ht,rfl⟩ := time_after (hu u le_rfl).1 hv
  obtain ⟨ha,hh,hb⟩ := hu t ht
  have hn := o.npos ha
  have hc := (Exposure.ratio ha hh).2
  have hm : 8*o.T t^4 ≤ exp (clock o κ t/2) := by
    rw [Landing.clock,add_div,exp_add,← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg]
    rw [show o.T t/2 = 1/2*o.T t by ring]
    exact (le_of_eq (by ring)).trans hb.le
  rw [rays,h.light ha,div_le_iff₀ hn,← div_le_iff₀' (exp_pos _),← exp_sub,
    show -clock o κ t - -1/2*clock o κ t = -(clock o κ t/2) by ring,exp_neg,
    inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact hc.trans ((mul_le_mul_of_nonneg_right hm hn.le).trans_eq (mul_comm ..))

theorem travel (hr : Exposure.Regular o) : ∃ R, Remaining R (rays g) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h.eventually hr)
  refine ⟨_,remaining (rays_cont h.toSolution) (fun _ => AreaWave.a_pos ..) (A := A) ?_⟩
  apply Integrable.mono' (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)/2 < 0) A)
    (rays_cont h.toSolution).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_eq_abs,abs_of_pos (show 0 < rays g t from AreaWave.a_pos ..)]
  exact hA _ (mem_Ioi.mp ht).le

theorem doubled (hr : Recover.Strip o κ c θ s k G) (hG : Solution P' G)
    (hk : 1 ≤ k) (hδ : exp (-3*clock o κ s) ≤ log 2)
    (ht : t ∈ Icc (clock o κ o.a) (clock o κ s)) (x : ℝ) :
    AreaWave.a G.v (t,x) ≤ 2*rays g t := by
  obtain ⟨u,hu,rfl⟩ := times le_rfl ht hr.active
  rw [rays,h.light hu.1]
  exact (Impulse.slip hr hG hk hu x).velocity hδ

end Radial

end
end Tidal.Reduced
