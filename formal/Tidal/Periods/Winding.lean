import Tidal.Periods.DistanceTest
import Tidal.Periods.Fence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
open Pilot (Plane jump Deck)
open Scattering (Space)
open Transport
variable {P : ℝ} {s : Geometry.Model} {r : Replica.Reference} {T l t : ℝ} {μ q : Plane}

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

open FreeFall (track)
open Optical
open Real

theorem avoids {f : ℝ → AddCircle P} {z : AddCircle P} [Fact (0 < P)]
    (h : Tendsto f atTop (𝓝 z)) : ∃ x, ∀ᶠ t in atTop, f t ≠ x := by
  have hp : 0 < P := Fact.out
  have h₀ : (0:ℝ) ∈ Ico 0 (0+P) := ⟨le_rfl,by linarith only [hp]⟩
  have h₁ : P/2 ∈ Ico 0 (0+P) := ⟨(half_pos hp).le,by linarith only [hp]⟩
  have he : ((0:ℝ) : AddCircle P) ≠ ((P/2:ℝ) : AddCircle P) := fun h' =>
    (half_pos hp).ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico h₀ h₁).mp h')
  obtain ⟨x,hx⟩ : ∃ x : AddCircle P, z ≠ x := by
    by_cases hz : z = ((0:ℝ) : AddCircle P)
    · exact ⟨_,hz.symm ▸ he⟩
    exact ⟨_,hz⟩
  exact ⟨x,h.eventually (isOpen_ne.mem_nhds hx)⟩

variable (h : Radial s r)
include h

theorem avoided (hr : residual s μ q ≠ 0) {x : AddCircle s.P}
    (he : ∀ᶠ T in atTop, (track s μ q T : AddCircle s.P) ≠ x) :
    ∃ l, Travel r.o l := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and (r.late.eventually he))
  let f := track s μ q ∘ r.clock
  have hc : ContinuousOn f (Ici A) := by
    have hu : ContinuousOn (r.line (track s μ q)) (Ici A) :=
      fun t ht => ((h.geodesic μ q).angle t (hA t ht).1).continuousAt.continuousWithinAt
    apply ((hu.sub (show ContinuousOn (fun _ => r.θ) (Ici A) from continuousOn_const)).div_const (exp r.κ)).congr
    intro t _
    change f t = (r.θ+exp r.κ*f t-r.θ)/exp r.κ
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (exp_pos _).ne']
  obtain ⟨b,hb⟩ := fence (x := x) hc (fun t ht => (hA t ht).2)
  refine distance_of_bounded h hr (b := |r.angle b|+|r.angle (b+s.P)|) ?_
  filter_upwards [eventually_ge_atTop A] with t ht
  have hh : Monotone r.angle := fun _ _ h' => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h' (exp_pos _).le)
  change |r.angle (f t)| ≤ _
  have hlo : -(|r.angle b|+|r.angle (b+s.P)|) ≤ r.angle b := by
    linarith only [neg_le_abs (r.angle b),abs_nonneg (r.angle (b+s.P))]
  exact abs_le.mpr ⟨hlo.trans (hh (hb t ht).1),
    (hh (hb t ht).2).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩

/-- At infinite travel every such geodesic crosses every meridian
arbitrarily late, even on the quotient. -/
theorem winding (hr : residual s μ q ≠ 0) (hi : ¬∃ l, Travel r.o l) (x : AddCircle s.P) :
    ∃ᶠ T in atTop, (track s μ q T : AddCircle s.P) = x :=
  fun he => hi (avoided h hr he)

theorem position_iff (hr : residual s μ q ≠ 0) :
    (∃ y : AddCircle s.P, Tendsto (fun T => (track s μ q T : AddCircle s.P)) atTop (𝓝 y)) ↔
      ∃ l, Travel r.o l := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  constructor
  · rintro ⟨_,hy⟩
    obtain ⟨_,he⟩ := avoids hy
    exact avoided h hr he
  rintro ⟨_,hw⟩
  exact ⟨_,((circle s.P).continuous.tendsto _).comp (tendsto_pi_nhds.mp (h.plane hw μ q) 0)⟩

end
end Tidal.Periods
