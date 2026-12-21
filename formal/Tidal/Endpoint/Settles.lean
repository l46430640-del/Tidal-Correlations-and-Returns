import Tidal.Endpoint.Continuous
import Tidal.Endpoint.Values

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Endpoint
noncomputable section
open scoped NNReal

open Tidal.Frame LocalWave Strip Tides
open scoped Matrix
variable {q g n b x : ℝ} {w : Wave}
variable {K : Set ℝ} {v N : ℝ → ℝ}

structure Settles (w : Wave) (K : Set ℝ) (v N : ℝ → ℝ) (b : ℝ) : Prop where
  compact : IsCompact K
  ordered : ∀ x ∈ K, 1 < v x
  pos : ∀ x ∈ K, 0 < N x
  parameter : ∀ x ∈ K, ContinuousAt v x
  density : ∀ x ∈ K, ContinuousAt N x
  limit : ∀ x ∈ K, w.Limit x (2*v x) (N x) b

theorem settled_continuous : Continuous settled := by
  refine Continuous.prodMk ?_ continuous_const
  apply continuous_pi
  intro i
  by_cases h : i = 0
  · subst i
    exact continuous_id
  · simp [rest,h]
    exact continuous_const

namespace Settles
variable (h : Settles w K v N b)
include h

theorem uniform {E : Type*} [MetricSpace E] (f : Probe → E)
    (hf : ∀ x ∈ K, ContinuousAt f (settled (2*v x))) :
    TendstoUniformlyOn (fun t x => f (sample w t x))
      (fun x => f (settled (2*v x))) atTop K := by
  apply uniform_limit h.compact
  · intro x hx
    have hv := continuousAt_const (y := (2:ℝ)) |>.mul (h.parameter x hx)
    exact (hf x hx).tendsto.comp (settled_continuous.continuousAt.tendsto.comp hv.tendsto)
  · exact fun x hx => (hf x hx).tendsto.comp (probe_limit (h.limit x hx))

theorem speed :
    TendstoUniformlyOn (fun t x => w.y t x .w) (fun x => 2*v x) atTop K :=
  uniform_limit h.compact (fun x hx => continuousAt_const.mul (h.parameter x hx))
    (fun x hx => (h.limit x hx).values 0)

theorem volume :
    TendstoUniformlyOn (fun t x => LocalWave.density (w.y t x)) N atTop K :=
  uniform_limit h.compact h.density (fun x hx => (h.limit x hx).density)

theorem potential : TendstoUniformlyOn w.q (fun _ => b) atTop K :=
  uniform_limit h.compact (fun _ _ => continuousAt_const) (fun x hx => (h.limit x hx).potential)

theorem eventually_inside :
    ∀ᶠ t in atTop, ∀ x ∈ K, 0 < w.y t x .w ∧
      Matrix.trace (tidal (sample w t x) ^ 2) ≠ 0 ∧ (index (sample w t x)).re ∈ Ioo (0:ℝ) 1 := by
  apply (eventually_prod_principal_iff (p := fun z : ℝ × ℝ =>
    0 < w.y z.1 z.2 .w ∧ Matrix.trace (tidal (sample w z.1 z.2) ^ 2) ≠ 0 ∧
      (index (sample w z.1 z.2)).re ∈ Ioo (0:ℝ) 1)).mp
  apply Filter.Eventually.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet)
  apply h.compact.mem_prod_nhdsSet_of_forall
  intro x hx
  have H := probe_limit (h.limit x hx)
  have ho := h.ordered x hx
  have hn := nonzero ho
  have hc := (Complex.continuous_re.continuousAt.comp (index_continuous hn)).tendsto.comp H
  have ht := ((tidal_continuous.pow 2).matrix_trace.continuousAt.tendsto.comp H)
  have hs : (index (settled (2*v x))).re ∈ Ioo (0:ℝ) 1 := by
    rw [index_eq (one_pos.trans ho),Complex.ofReal_re]
    exact shape ho
  have hp : (0:ℝ) < rest (2*v x) 0 := mul_pos (by norm_num) (one_pos.trans ho)
  exact (((h.limit x hx).values 0).eventually (lt_mem_nhds hp)).and
    ((ht.eventually (eventually_ne_nhds hn)).and (hc.eventually (isOpen_Ioo.mem_nhds hs)))

end Settles

end
end Tidal.Endpoint
