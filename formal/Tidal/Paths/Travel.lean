import Tidal.Paths.Optical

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

theorem Route.Runs.travel (h : γ.Runs s a)
    (hf : ∀ᶠ t in atTop, speed s (t,γ.label a t) = velocity r t) :
    ∀ᶠ u in atTop, ∀ v ≥ u,
      |γ.label a v-γ.label a u| ≤ light r v - light r u := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop (γ.T a),eventually_ge_atTop B] with u hu hb v huv
  rcases huv.eq_or_lt with he|he
  · simp [he]
  obtain ⟨hi,hi'⟩ := h.reaches hu
  obtain ⟨hj,hj'⟩ := h.reaches (hu.trans huv)
  have hl : γ.mark a u ≤ γ.mark a v := by
    by_contra! hn
    exact he.not_ge (hj'.symm.trans_le ((h.mono hj hi hn.le).trans_eq hi'))
  have ht (t) (hn : t ∈ Icc (γ.mark a u) (γ.mark a v)) :
      speed s (γ.point t) = velocity r (γ.T t) := by
    have hw := hi.trans hn.1
    have hx := hB (γ.T t) (hb.trans (hi'.symm.trans_le (h.mono hi hw hn.1)))
    rwa [h.position hw] at hx
  have hx := (h.segment hi hl).optical ht
  rwa [hi',hj'] at hx

theorem Route.Runs.optical (h : γ.Runs s a) (hc : Records.Copies s r (γ.label a)) :
    ∀ᶠ u in atTop, ∀ v ≥ u,
      |r.line (γ.label a) v-r.line (γ.label a) u| ≤ Sheets.epoch r.o v-Sheets.epoch r.o u := by
  have hf : ∀ᶠ t in atTop, speed s (t,γ.label a t) = velocity r t :=
    Records.forward r (hc.mono fun _ hv => matching hv)
  filter_upwards [eventually_ge_atTop r.o.a,r.late.eventually (h.travel hf)] with u hu ht v hv
  have hh := ht _ (r.order.monotoneOn hu (hu.trans hv) hv)
  rw [light_epoch,light_epoch,← sub_div,le_div_iff₀ (exp_pos _),mul_comm] at hh
  rw [Reference.line,Reference.line,Reference.angle,Reference.angle,add_sub_add_left_eq_sub,
    ← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  exact hh

end
end Tidal.Paths
