import Tidal.Replica.Box
import Tidal.Panorama.Domain

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Axis
variable {u v θ M ρ : ℝ}

theorem room (r : Reference) (a : ℝ) : Tendsto (fun t => (t-a)*r.o.h t) atTop atTop := by
  obtain ⟨z,hz⟩ := Passage.arrangement r.o
  have hh : Tendsto (fun t => (t-r.o.a)*r.o.h t) atTop atTop := by
    rw [← hz]
    exact Panorama.room z
  exact (hh.atTop_add (r.o.h_zero.const_mul (r.o.a-a))).congr' <|
    .of_forall fun t => by ring

theorem inner_time (r : Reference) (a M : ℝ) :
    ∀ᶠ t in atTop, ∀ x u : ℝ, |u| ≤ M → a < (r.chart t x).clock u := by
  filter_upwards [eventually_ge_atTop r.o.a,(room r a).eventually (eventually_gt_atTop M)]
    with t ht hh x u hu
  change a < t+u/r.o.h t
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (r.o.hpos ht)]
  linarith only [(abs_le.mp hu).1,hh]

theorem inner_space (r : Reference) (M : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ t in atTop, ∀ x v : ℝ, |v| ≤ M → |r.label ((r.chart t x).angle v)-x| < ρ := by
  have hh := ((Zoom.ratio_zero r.o).mul_const M).div_const (exp r.κ)
  rw [zero_mul,zero_div] at hh
  filter_upwards [eventually_ge_atTop r.o.a,hh.eventually (gt_mem_nhds hρ)] with t ht hv x v hu
  have he : r.label ((r.chart t x).angle v)-x = r.o.R t/r.o.h t*v/exp r.κ := by
    rw [Reference.label,Reference.chart,Zoom.Chart.angle,Zoom.Chart.H,Zoom.Chart.R,Reference.angle]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (exp_pos _),abs_mul,abs_of_pos (div_pos (r.o.rpos ht) (r.o.hpos ht))]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (div_pos (r.o.rpos ht) (r.o.hpos ht)).le) (exp_pos _).le).trans_lt hv

def Inside (s : Model) (r : Reference) (a t x M : ℝ) :=
  r.o.a ≤ t ∧ ∀ u v : ℝ, |u| ≤ M → |v| ≤ M →
    r.o.a < (r.chart t x).clock u ∧
    Vertical s r a ((r.chart t x).clock u) (r.label ((r.chart t x).angle v))

theorem Cylinder.boxes (hc : Cylinder s r E J) (ha : r.o.a ≤ a) (he : E < r.clock a)
    (M : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ t in atTop, ∀ x, (∀ y, |y-x| < ρ → y ∈ J) → Inside s r a t x M := by
  filter_upwards [eventually_ge_atTop r.o.a,inner_time r a M,inner_space r M hρ]
    with t ht h₁ h₂ x hx
  refine ⟨ht,fun u v hu hv => ⟨ha.trans_lt (h₁ x u hu),?_⟩⟩
  intro l hl
  rw [uIcc_of_le (h₁ x u hu).le] at hl
  have hs := ha.trans hl.1
  have hh := hc (r.site l _) (he.trans_le (r.order.monotoneOn ha hs hl.1)) (hx _ (h₂ x v hv))
  simp only [Reference.site,Reference.left hs] at hh
  exact hh

end
end Tidal.Replica
