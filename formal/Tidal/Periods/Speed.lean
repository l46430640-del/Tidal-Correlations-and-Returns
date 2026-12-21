import Tidal.Periods.Strip
import Tidal.Transport.Distance
import Tidal.Uniqueness.Injective

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
variable {E X I : Type} [AddCommGroup E] [TopologicalSpace E]
  [MeasureSpace E]
  [TopologicalSpace X] [MeasureSpace X] [InvolutiveNeg I]
  {π₀ : E → X} {D : Set E} {δ : I → E} {F : E → E}

open Pilot (Plane jump Deck)
open Scattering (Space)
open Transport
variable {P : ℝ} {s : Geometry.Model} {r : Replica.Reference} {T l : ℝ} {μ : Plane}

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

open Real

/-- Transverse light speed per unit square root of physical area. -/
def BoundedSpeed (s : Geometry.Model) :=
  ∃ C : ℝ, ∀ᶠ T in atTop, Reduced.rays s.g T ≤ C*exp (-(T/2))

theorem bounded_iff (s : Geometry.Model) :
    BoundedSpeed s ↔ ∃ C ≥ (1:ℝ), ∀ᶠ T in atTop, exp (-T) ≤ C^2*s.g.density (T,0)^2 := by
  have he {C T : ℝ} (hC : 1 ≤ C) : Reduced.rays s.g T ≤ C*exp (-(T/2)) ↔
      exp (-T) ≤ C^2*s.g.density (T,0)^2 := by
    have hn := s.g.pos (T,0)
    have hr : exp (-T) = exp (-(T/2))^2 := by
      rw [sq,← exp_add]; congr 1; ring
    rw [Reduced.rays,← s.g.light]
    change exp (-T)/_ ≤ _ ↔ _
    rw [div_le_iff₀ hn,hr,← mul_pow,
      sq_le_sq₀ (exp_pos _).le (mul_nonneg (zero_le_one.trans hC) hn.le),sq,
      mul_right_comm C, mul_le_mul_iff_left₀ (exp_pos _)]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨max 1 C,le_max_left ..,?_⟩
    filter_upwards [hC] with T hT
    exact (he (le_max_left ..)).mp (hT.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le))
  rintro ⟨C,hC,hh⟩
  exact ⟨C,hh.mono fun _ ht => (he hC).mpr ht⟩

theorem coarse {s : Geometry.Model}
    (he : ∀ᶠ T in atTop, 1 ≤ s.g.density (T,0)*T^2) : BoundedSpeed s := by
  refine (bounded_iff s).mpr ⟨1,le_rfl,?_⟩
  filter_upwards [he,Shadow.dominates (by norm_num : (0:ℝ)<1) 4 1] with T ht hx
  rw [one_mul,one_mul] at hx
  rw [one_pow,one_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [one_le_pow₀ ht (n := 2),mul_le_mul_of_nonneg_right hx.le
    (sq_nonneg (s.g.density (T,0)))]

theorem reconstruct (h : Radial s r) (hb : BoundedSpeed s) : Uniqueness.Terminal r.o := by
  obtain ⟨C,hC,he⟩ := (bounded_iff s).mp hb
  let D := max 1 (exp (r.κ/2)*C)
  apply Uniqueness.Terminal.of_square h.zero (show 1 ≤ D from le_max_left ..)
  filter_upwards [r.late.eventually he,eventually_ge_atTop (0:ℝ)] with t ht ht'
  have hu := h.copy ht' 0
  change exp (-r.clock t) ≤ C^2*s.g.density (r.site t 0)^2 at ht
  rw [hu.density] at ht
  have hx : r.o.R t = exp (r.κ/2)^2*exp (-r.clock t) := by
    rw [← r.o.area_eq hu.1,sq,← exp_add,← exp_add,Replica.Reference.clock,Landing.clock]
    congr 1
    ring
  rw [hx]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (exp_pos _).le (zero_le_one.trans hC)) (le_max_right ..) 2) (sq_nonneg _)

theorem distance_limit (h : Radial s r) (hb : BoundedSpeed s) :
    ∃ l, Tendsto (fun T => ∫ u in s.A..T, Reduced.rays s.g u) atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := (reconstruct h hb).light
  refine ⟨l/exp r.κ,h.travel_iff.mp ⟨h.zero,?_⟩⟩
  rwa [mul_div_cancel₀ _ (exp_pos _).ne']

end
end Tidal.Periods
