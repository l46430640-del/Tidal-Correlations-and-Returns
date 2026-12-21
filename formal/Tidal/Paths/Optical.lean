import Tidal.Paths.Reading
import Tidal.Records.Arcs

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

def light (r : Reference) (t : ℝ) := Sheets.light r.o (t-r.κ) / exp r.κ
def velocity (r : Reference) (t : ℝ) := Causal.radialSpeed r.o (t-r.κ) / exp r.κ

theorem light_diff (r : Reference) (t : ℝ) :
    HasDerivAt (light r) (velocity r t) t := by
  have he := (Sheets.dlight r.o (t-r.κ)).comp t ((hasDerivAt_id' t).sub_const r.κ)
  rw [mul_one] at he
  exact he.div_const _

theorem smooth_light (r : Reference) : ContDiff ℝ 1 (light r) :=
  ((Causal.smooth_radius _ _).comp (contDiff_id.sub contDiff_const)).div_const _

theorem light_epoch (r : Reference) (t : ℝ) :
    light r (r.clock t) = Sheets.epoch r.o t / exp r.κ := by
  rw [light,Reference.clock,Landing.clock,add_sub_cancel_right]
  rfl

theorem matching {x : ℝ} (hc : Copy s r t x) :
    speed s (r.clock t,x) = velocity r (r.clock t) := by
  rw [show speed s (r.clock t,x) = _ from hc.speed,velocity,Reference.clock,Landing.clock,
    add_sub_cancel_right,Causal.at_area hc.1,← hc.area,Model.R,Reference.site,Reference.clock,
    Landing.clock]
  dsimp only
  have he := exp_pos r.κ
  have hn := r.o.npos hc.1
  field_simp

theorem Route.Causal.optical (h : γ.Causal s a b)
    (hc : ∀ t ∈ Icc a b, speed s (γ.point t) = velocity r (γ.T t)) :
    |γ.x b-γ.x a| ≤ light r (γ.T b) - light r (γ.T a) := by
  apply Causal.compare (light_diff r) (smooth_light r) h.order h.time h.position
  filter_upwards [h.past.directed] with t ht hh
  obtain ⟨hd,v,ho,hb,hv⟩ := ht hh
  have hi := causal _ _ hv
  rw [ho,hb] at hi
  rw [← hc _ hh,mul_comm,← div_le_iff₀ (show 0 < speed s (γ.point t) from a_pos ..)]
  have hn : 0 < speed s (γ.point t) := a_pos ..
  rw [← abs_of_pos hn,← abs_div]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hd
  rw [sq_abs]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hi

end
end Tidal.Paths
