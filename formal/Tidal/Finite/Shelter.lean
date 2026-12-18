import Tidal.Counting.Observe
import Tidal.Vacuum.World

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical
open Selection

/-! The radial solution is needed only on the backwards cones of
this finite segment. Its continuation past the segment is arbitrary
as far as the detector is concerned. -/

variable {a : Train} {θ : ℝ → ℝ} {v : ℝ → Particle.Velocity}
variable {U : Flux.Base} {δ d C σ c l ε B t : ℝ}

theorem shelter (h : Setup δ d C σ U) (ha : Launch a (datum U (l+ε)))
    (hs : SpeedOn a.o B) (hg : Particle.Geodesic a.o θ v) (hy : θ 0 ∈ second d)
    (ht : a.o.a ≤ t) (hu : t ≤ B) :
    Flying a.o θ (margin d) t ∧ strip a.o (-1) (margin d) t (θ t) := by
  have hb := (launch_budget ha).trans_lt h.small
  have hc : CausalOn a.o θ a.o.a t := by
    intro s hh
    obtain ⟨w,hw,hv⟩ := travels hg s hh.1
    refine ⟨_,hv,?_⟩
    rw [abs_mul,abs_of_pos (a.o.rpos hh.1)]
    exact mul_le_of_le_one_right (a.o.rpos hh.1).le hw
  have hd := hc.limited (hs.mono hu) le_rfl ht
  have he := Data.signed (by simp : |(-1:ℝ)| = 1) (θ a.o.a) (θ t)
  rw [abs_sub_comm] at he
  have hp : 0 < budget a.o t := reach_pos _
  have h0 : θ a.o.a ∈ second d := ha.start.symm ▸ hy
  unfold strip
  refine ⟨⟨?_,travels hg t ht⟩,?_⟩
  · linarith only [he,hd,hb,h.arcs.lower h0,h.arcs.buffer,hp,neg_le_abs (sin (θ t))]
  linarith only [he,hd,hb,h.arcs.lower h0,hp]

theorem local_right (h : Setup δ d C σ U) (ha : Launch a (datum U (l+ε)))
    (hs : SpeedOn a.o B) (hg : Particle.Geodesic a.o θ v) (hy : θ 0 ∈ second d)
    (z : Vacuum.World U c l (margin d) ε) (ht : a.o.a ≤ t) (hu : t < B) :
    Vacuum.Local z.g a.o c t (θ t) := by
  have hw : ContinuousAt (fun p : ℝ × ℝ => 2*margin d+budget a.o a.o.a-budget a.o p.1)
      (t,θ t) :=
    continuousAt_const.sub (show ContinuousAt (budget a.o ∘ Prod.fst) (t,θ t) from
      (dbudget ht).continuousAt.comp continuousAt_fst)
  have hv : ContinuousAt (fun p : ℝ × ℝ => -1*sin p.2) (t,θ t) := by fun_prop
  have hb : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,θ t), p.1 < B :=
    continuousAt_fst.eventually (gt_mem_nhds hu)
  filter_upwards [hw.eventually_lt hv (shelter h ha hs hg hy ht hu.le).2,hb] with p hp he hj
  unfold Vacuum.Match Vacuum.site
  rw [← a.o.area_eq hj]
  exact Domain.finite_agreement (by simp : |(-1:ℝ)| = 1) ha hj (hs.mono he.le) z.evolves
    (fun _ hx => cover_right h.arcs.buffer ha hx c) hp

end
end Tidal.Finite
