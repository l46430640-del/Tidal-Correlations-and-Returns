import Tidal.Disk.RealData

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

/-- The integrable bound is required only on the time interval, and need
not be continuous. -/
structure Envelope (S : Set ℝ) (ε : ℝ → ℝ) : Prop where
  nonneg : ∀ t ∈ S, 0 ≤ ε t
  finite : IntegrableOn ε S
  small : 512 * (∫ t in S, ε t) ≤ 1

def remaining (S : Set ℝ) (ε : ℝ → ℝ) (t : ℝ) := ∫ s in S ∩ Ioi t, ε s

namespace Envelope

variable {S : Set ℝ} {ε : ℝ → ℝ} (b : Envelope S ε) (I : Segment S)
  {X : Type*} [NormedAddCommGroup X] {x : X} {t : ℝ}

def window (I : Segment S) (b : Envelope S ε) : Window where
  times := S
  closed := I.closed
  rate := fun t => 128 * S.indicator ε t
  nonneg := by
    intro t
    apply mul_nonneg (by norm_num)
    exact indicator_nonneg b.nonneg _
  finite := ((integrable_indicator_iff I.closed.measurableSet).mpr b.finite).const_mul _

theorem rate (ht : t ∈ S) : (b.window I).rate t / 128 = ε t := by
  change 128 * S.indicator ε t / 128 = _
  rw [indicator_of_mem ht]
  ring

theorem tail (t : ℝ) : (b.window I).tail t = 128 * remaining S ε t := by
  change (∫ s in Ioi t, 128 * S.indicator ε s) = _
  rw [integral_const_mul, setIntegral_indicator I.closed.measurableSet, inter_comm]
  rfl

theorem bound (t : ℝ) : (b.window I).tail t ≤ 1/4 := by
  rw [b.tail I t]
  have hm : remaining S ε t ≤ ∫ s in S, ε s := by
    apply setIntegral_mono_set b.finite _ (.of_forall inter_subset_left)
    filter_upwards [ae_restrict_mem I.closed.measurableSet] with s hs
    exact b.nonneg s hs
  linarith [b.small]

theorem weight {r : ℝ} (hx : ‖x‖ < 3/4 - r^2) (t : ℝ) :
    r ≤ (b.window I).weight t x := by
  unfold Window.weight
  apply Real.le_sqrt_of_sq_le
  rw [Window.d_eq,Window.radius]
  linarith [b.bound I t]

theorem member (hx : ‖x‖ < 3/4) (t : ℝ) : x ∈ (b.window I).disk t := by
  rw [Window.inside,Window.radius]
  linarith [b.bound I t]

include b I in
theorem tends : Tendsto (remaining S ε) atTop (𝓝 0) := by
  have ht := (b.window I).tail_zero.div_const (128:ℝ)
  rw [zero_div] at ht
  apply ht.congr'
  exact .of_forall fun t => by simp only [b.tail I t]; ring

end Envelope

theorem remaining_zero {S : Set ℝ} {b : ℝ} (hb : IsGreatest S b) (ε : ℝ → ℝ) :
    remaining S ε b = 0 := by
  have he : S ∩ Ioi b = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
    (mem_Ioi.mp h.2).not_ge (hb.2 h.1)
  simp [remaining, he]

end
end Tidal.Disk
