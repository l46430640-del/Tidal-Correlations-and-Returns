import Tidal.BandFlux.Chart

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


def root (x : State) := Turn.State.h x + gap x
def signed (x : State) := x 2 / reading x
def coordinates (x : State) : Screen := ![x 0,signed x,reading x,contrast x]

variable (hz : x 1 = 0) (hp : x 2 ≠ 0)

theorem root_pos (x : State) : 0 < root x :=
  add_pos_of_pos_of_nonneg (Turn.State.hpos _) (sqrt_nonneg _)

include hz in
theorem bound (hz' : Turn.State.h x ≤ H) : root x ≤ 2*H := by
  have hg : gap x ≤ Turn.State.h x :=
    le_of_sq_le_sq (by linarith [(gap_sq hz).1,sq_nonneg (speed x)]) (Turn.State.hpos x).le
  unfold root
  linarith

include hz hp in
theorem good : Good (coordinates x) := by
  have hr := (reading_eq hz (abs_pos.mpr hp)).1
  exact ⟨div_ne_zero hp hr.1.ne',hr⟩

include hz hp in
theorem magnitude : |signed x| = root x := by
  have hr := (reading_eq hz (abs_pos.mpr hp)).1
  rw [signed,abs_div,abs_of_pos hr.1,div_eq_iff hr.1.ne']
  exact (mul_div_cancel₀ _ (root_pos _).ne').symm

include hz in
theorem partner : root x * reading x ^ 2 = Turn.State.h x-gap x := by
  have h := root_pos x
  change root x*(speed x / root x)^2 = _
  field_simp
  unfold root
  linarith only [(gap_sq hz).1]

include hz in
theorem quotient : exp (contrast x) =
    (gap x + (Turn.State.h x - 2*Turn.State.n x)) /
    (gap x - (Turn.State.h x - 2*Turn.State.n x)) := by
  have he := abs_lt.mp (gap_strict hz)
  rw [contrast,exp_log (div_pos (by linarith) (by linarith))]

include hz in
theorem gap_ratio : (1+exp (contrast x)) * (gap x - (Turn.State.h x-2*Turn.State.n x)) =
    2*gap x := by
  have he := abs_lt.mp (gap_strict hz)
  rw [quotient hz,add_mul,div_mul_cancel₀ _ (by linarith)]
  ring

include hz in
theorem density : root x * (1+reading x^2*exp (contrast x)) =
    2*Turn.State.n x * (1+exp (contrast x)) := by
  rw [mul_add,mul_one,← mul_assoc,partner hz,root]
  linarith only [gap_ratio hz]

include hz in
theorem twist : (root x * (1-reading x^2))^2 * exp (contrast x) =
    Turn.State.φ x * (1+exp (contrast x))^2 := by
  have he : root x * (1-reading x^2) = 2*gap x := by
    rw [mul_sub,mul_one,partner hz,root]; ring
  have hq : (gap x - (Turn.State.h x-2*Turn.State.n x))^2*exp (contrast x) =
      Turn.State.φ x := by
    have hp' := abs_lt.mp (gap_strict hz)
    rw [quotient hz,sq,mul_assoc,mul_div_cancel₀ _ (by linarith)]
    linarith only [(gap_sq hz).2.1]
  rw [he,← gap_ratio hz,mul_pow,mul_assoc,hq,mul_comm]

end
end Tidal.BandFlux
