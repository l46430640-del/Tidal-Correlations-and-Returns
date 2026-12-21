import Tidal.Invariant.Physical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

open Weaver Geometry Replica
variable {s : Model} {r : Reference} {e : Axis → Boost.Four} {p : Point}

/-- The scale is in the physical area time. Both the choice of label
and the observer's velocity can change arbitrarily from slice to slice. -/
def Growth (s : Model) (S : Set Point) := ∃ c : ℝ, 0 < c ∧
    ∀ᶠ T in atTop, ∀ x : ℝ, (T,x) ∈ S → c*T^2 ≤ Model.R (T,x)^6*‖s.scalar (T,x)‖

theorem virial (r : Reference) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
    0 ≤ r.clock t*r.o.h t ∧ r.clock t*r.o.h t ≤ C := by
  obtain ⟨C,hC,hc⟩ := Flux.virial_tail r.o
  refine ⟨2*C,by linarith,?_⟩
  filter_upwards [hc,r.late.eventually (eventually_ge_atTop 0),eventually_ge_atTop r.o.a,
    r.o.T_atTop.eventually (eventually_ge_atTop r.κ)] with t ht hh ha hu
  refine ⟨mul_nonneg hh (r.o.hpos ha).le,?_⟩
  rw [Reference.clock,Landing.clock]
  linarith only [mul_le_mul_of_nonneg_right hu (r.o.hpos ha).le,ht.2.2]

theorem growth {S : Set Point} (h : ∀ᶠ T in atTop, ∀ x : ℝ, (T,x) ∈ S →
    Copy s r (r.time T) x) : Growth s S := by
  obtain ⟨C,hC,hc⟩ := virial r
  refine ⟨strength s r/(64*C^2),div_pos (strength_pos ..) (by positivity),?_⟩
  filter_upwards [h,r.time_late.eventually hc,r.time_late.eventually (uniform s r),
    eventually_ge_atTop (r.clock r.o.a)] with T ht hh hu ha x hx
  specialize hu x (ht x hx)
  simp only [Reference.site,Reference.right ha] at hu hh
  have he := pow_le_pow_left₀ hh.1 hh.2 2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg T),
    mul_le_mul_of_nonneg_right he (show 0 ≤ 64 * Model.R (T,x)^6*‖s.scalar (T,x)‖ by positivity)]

theorem strip (hr : Cylinder s r t (Set.univ)) : Growth s univ :=
  growth (r := r) ((eventually_gt_atTop t).mono fun T h x _ => hr (T,x) h (mem_univ _))

theorem radial {κ c : ℝ} (h : Returns.Initial s o κ c θ) : Growth s univ :=
  strip ((Returns.represents h.radial).all (s := s))

theorem arc {J : Set ℝ} (hr : Cylinder s r t J) : Growth s (Set.univ ×ˢ J) :=
  growth (r := r) ((eventually_gt_atTop t).mono fun T h x hx => hr (T,x) h hx.2)

theorem Growth.frames {S : Set Point} (h : Growth s S) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ∀ x : ℝ, (T,x) ∈ S →
      ∀ e, Gauge.Ortho e →
        c*T^2 ≤ Model.R (T,x)^6 * ‖Matrix.trace (s.rest (T,x) e ^ 2)‖ ∧
        c*T^2 ≤ Model.R (T,x)^6 *
          (Optics.electric (s.rest (T,x) e) + Optics.magnetic (s.rest (T,x) e)) := by
  obtain ⟨c,hc,ht⟩ := h
  refine ⟨c,hc,ht.mono ?_⟩
  intro T h x hx e he
  rw [← (observer s _ he).1]
  exact ⟨h x hx,(h x hx).trans
    (mul_le_mul_of_nonneg_left (observer s _ he).2 (by positivity))⟩

end
end Tidal.Invariant
