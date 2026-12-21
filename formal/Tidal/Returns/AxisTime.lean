import Tidal.Returns.Extract

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State Geometry Quadrature
variable {x : State} {A κ K c θ P : ℝ} {b : Marked.Base} {s r : Model} {o : Orbit}

open Replica
variable {t T : ℝ}

theorem through_time (h : Reduced.Radial o κ c θ s.P s.g)
    (hT : Landing.clock o κ o.a ≤ T) :
    let r := Returns.base o κ c θ
    state s κ θ T = chart o (r.time T) ∧
    s.g.record T = record (state s κ θ T) κ c θ := by
  let r := Returns.base o κ c θ
  have he : Landing.clock o κ (r.time T) = T := Reference.right (r := r) hT
  have ht : o.a ≤ r.time T := r.time_mem T
  have hs := along h ht
  rw [he] at hs
  refine ⟨hs,?_⟩
  rw [hs,chart_record ht,← h.slices _ ht,he]

theorem Initial.reconstruct (h : Initial s o κ c θ) (T : ℝ) :
    Flux.Active (state s κ θ T) ∧ s.g.record T = record (state s κ θ T) κ c θ ∧
    constant T κ θ (s.g.record T) = c := by
  obtain ⟨w,hw,ht,hg⟩ := h.entire T
  obtain ⟨hs,hh⟩ := through_time hg ht
  refine ⟨?_,hh,?_⟩
  · rw [hs]
    exact Flux.active_chart hw (hw ▸ (Returns.base w κ c θ).time_mem T)
  · rw [hh]
    exact constant_record (sub_add_cancel T κ)

def velocity (x : State) : State := (n x)⁻¹ • field x

theorem Initial.deriv (h : Initial s o κ c θ) (T : ℝ) :
    HasDerivAt (state s κ θ) (velocity (state s κ θ T)) T := by
  obtain ⟨w,_,ht,hg⟩ := h.entire (T-1)
  let r := Returns.base w κ c θ
  have hh : r.clock w.a < T := ht.trans_lt (sub_lt_self T one_pos)
  have hm : w.a ≤ r.time T := r.time_mem T
  rw [(through_time hg hh.le).1,velocity,Flux.chart_n hm]
  refine ((chart_deriv w hm).scomp T (Reference.time_diff (r := r) hh)).congr_of_eventuallyEq ?_
  exact (eventually_gt_nhds hh).mono fun _ hu => (through_time hg hu.le).1

end
end Tidal.Returns
