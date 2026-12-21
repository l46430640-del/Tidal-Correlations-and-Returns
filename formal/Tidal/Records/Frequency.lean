import Tidal.Records.Pair
import Tidal.Chronicles.Frequency
import Tidal.Chronicles.Enumeration

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

theorem forward {f : ℝ → Prop} (r : Reference) (h : ∀ᶠ t in atTop, f (r.clock t)) :
    ∀ᶠ T in atTop, f T := by
  filter_upwards [r.time_late.eventually h,eventually_ge_atTop (r.clock r.o.a)] with T hi ht
  rwa [Reference.right ht] at hi

theorem frequency (h : Match r A F J Z) (hh : Latitude.Frequency A (D ∘ r.clock) d) :
    Latitude.Frequency J D d := by
  apply forward r
  filter_upwards [hh,h.late] with a hi ha
  apply Reference.transfer (r := r)
  apply hi.congr'
  filter_upwards [eventually_ge_atTop r.o.a] with b hb
  simp only [Function.comp_apply,(ha.segment hb).ncard_eq]

theorem rates (h : Match r A F J Z) (hh : Chronicles.Rates A F (fun t => log (r.o.T t)))
    (ht : Tendsto (fun t => D (r.clock t)/log (r.o.T t)) atTop (𝓝 1)) :
    Chronicles.Rates J Z D :=
  fun _ _ hu hv _ hl hh' => frequency (h.sample _) (Summits.transfer (hh _ _ hu hv _ hl hh') ht)

theorem scale (r : Reference) :
    Tendsto (fun t => log (r.clock t)/log (r.o.T t)) atTop (𝓝 1) := by
  have h₀ := r.o.T_atTop
  have he : Tendsto (fun t => r.clock t/r.o.T t) atTop (𝓝 1) := by
    have hh := (h₀.const_div_atTop r.κ).const_add 1
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [h₀.eventually (eventually_gt_atTop 0)] with t ht
    rw [Reference.clock,Landing.clock,add_div,div_self ht.ne']
  have hl := (he.log one_ne_zero).div_atTop (tendsto_log_atTop.comp h₀)
  have hu := hl.add_const 1
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [r.late.eventually (eventually_gt_atTop 0),
    h₀.eventually (eventually_gt_atTop 1)] with t hy ht
  simp only [Function.comp_apply]
  rw [log_div hy.ne' (zero_lt_one.trans ht).ne',sub_div,div_self (log_pos ht).ne',sub_add_cancel]

end
end Tidal.Records
