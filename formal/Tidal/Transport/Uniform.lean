import Tidal.Transport.Costs

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

open Volterra (Exact Through Trajectory)
open Optical (Travel)

variable {B D L M : ℝ} {U : Set Space} {f : ℝ → ℝ}

/-- The first potential may vary around the circle. Only variation of
the second potential couples to the unbounded second charge. -/
def Strip (s : Model) (B : ℝ) (U : Set Space) :=
  ∃ D, 0 ≤ D ∧ Slope (s.b 1) D ∧ ∀ z ∈ U, |z.1.1 0| ≤ B ∧ |z.1.1 1| *D ≤ B

theorem compact_strip (s : Model) (hk : IsCompact U) : ∃ B, Strip s B U := by
  obtain ⟨D,hD,hd⟩ := variation s 1
  have hc : Continuous (fun z : Space => z.1.1 0) := by fun_prop
  have he : Continuous (fun z : Space => z.1.1 1) := by fun_prop
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn he.continuousOn
  refine ⟨max a (b*D),D,hD,hd,fun z hz => ⟨(ha z hz).trans (le_max_left ..),?_⟩⟩
  exact (mul_le_mul_of_nonneg_right (hb z hz) hD).trans (le_max_right ..)

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem uniform (hu : Strip s B U) :
    TendstoUniformlyOn (flow s) (finish s) atTop U := by
  obtain ⟨D,hD,hd,hb⟩ := hu
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  obtain ⟨L,hL,hl⟩ := final_variation s r g
  obtain ⟨a,ha⟩ := h.position_bound hw 0
  obtain ⟨b,hh⟩ := h.position_bound hw 1
  have ht : Tendsto (remaining r l) atTop (𝓝 0) := by
    simpa only [sub_self,zero_div] using! (hw.limit.const_sub l).div_const (exp r.κ)
  have hx := ht.const_mul a
  have hy := ht.const_mul b
  have hv := (tendsto_exp_neg_atTop_nhds_zero.comp r.late).mul r.o.h_zero
  have hp := ((hv.const_mul (gain B)).div_const s.K).add (ht.const_mul (B*L+B))
  simp only [mul_zero,zero_div,add_zero] at hx hy hp
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop s.A,r.time_late.eventually (ht.eventually_lt_const he),
    r.time_late.eventually (hx.eventually_lt_const he),r.time_late.eventually (hy.eventually_lt_const he),
    r.time_late.eventually (hp.eventually_lt_const he)] with T hT h₀ h₁ h₂ h₃ z hz
  have hu := h.nonneg T
  have hv := h.zero.le.trans hu
  rw [dist_comm,Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff]
  refine ⟨⟨?_,(dist_pi_lt_iff he).mpr ?_⟩,(dist_pi_lt_iff he).mpr ?_⟩
  · rw [show (finish s z).1 = _ from (h.coordinates hw z).1]
    change dist z.1.1 z.1.1 < _
    rwa [dist_self]
  · have he := h.displacement hw hu z
    have hi := h.canonical_bound hw g hl hd hu z
    rw [h.earlier hT] at he hi
    simp only [Function.comp_apply,h.earlier hT] at h₃
    intro i
    rw [Real.dist_eq]
    fin_cases i
    · exact he.trans_lt h₀
    apply hi.trans_lt
    refine lt_of_le_of_lt ?_ h₃
    have hg : gain (z.1.1 0) ≤ gain B := by
      have hm := pow_le_pow_left₀ (abs_nonneg _) (hb z hz).1 2
      rw [sq_abs] at hm
      unfold gain
      gcongr
    apply add_le_add
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hg (mul_pos (exp_pos _) (r.o.hpos hv)).le) s.positive.le
    have hc := add_le_add (mul_le_mul_of_nonneg_right (hb z hz).1 hL) (hb z hz).2
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
      (mul_le_mul_of_nonneg_right hc ((abs_nonneg _).trans he))
  have hq := ha _ hu z
  have hk := hh _ hu z
  rw [h.earlier hT] at hq hk
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · exact hq.trans_lt h₁
  exact hk.trans_lt h₂

theorem uniform_strip (hc : ∀ x y, s.b 1 x = s.b 1 y) (B : ℝ) :
    TendstoUniformlyOn (flow s) (finish s) atTop (Optical.strip B) := by
  apply h.uniform hw (B := B)
  refine ⟨0,le_rfl,fun x y => by simp [hc x y],fun z hz => ⟨hz,?_⟩⟩
  rw [mul_zero]
  exact (abs_nonneg _).trans hz

theorem forward : TendstoLocallyUniformly (flow s) (finish s) atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hk
  obtain ⟨_,hb⟩ := compact_strip s hk
  exact h.uniform hw hb

end Radial

end
end Tidal.Transport
