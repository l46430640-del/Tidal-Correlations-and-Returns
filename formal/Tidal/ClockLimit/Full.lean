import Tidal.ClockLimit.Signal
import Tidal.ClockLimit.Homogeneous
import Tidal.ClockLimit.Radial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open FreeFall
variable {K : Set Launch}

/-- Clocks converge on the entire half-line, including their endpoints.
The singularity need not have the same asymptotic regime in the approximants. -/
def Close (s f : Model) (d : Bool) (b : Launch) (ε : ℝ) :=
  |lifetime f d b-lifetime s d b| < ε ∧
    ∀ t ≥ s.A, |elapsed f d b t-elapsed s d b t| < ε ∧ |left f d b t-left s d b t| < ε

theorem tail {f : Model} (hb : s.A ≤ B) (hε : 0 < ε)
    (hs : ∀ t ≥ B, left s d b t ∈ Ioo 0 (ε/4))
    (hf : ∀ t ≥ B, left f d b t ∈ Ioo 0 (ε/4))
    (h : ∀ t ∈ Icc s.A B, dist (elapsed f d b t) (elapsed s d b t) < ε/4) :
    Close s f d b ε := by
  have hu (t) (ht : t ∈ Icc s.A B) := h t ht
  simp only [Real.dist_eq,abs_lt] at hu
  have hv (t) (ht : B ≤ t) : |left f d b t-left s d b t| < ε/4 := by
    rw [abs_lt]
    constructor <;> linarith only [(hf _ ht).1,(hs _ ht).1,(hf _ ht).2,(hs _ ht).2]
  have ht := abs_lt.mp (hv B le_rfl)
  unfold left at ht
  have he : |lifetime f d b-lifetime s d b| < ε/2 := by
    rw [abs_lt]
    constructor <;> linarith only [ht,hu B ⟨hb,le_rfl⟩]
  refine ⟨he.trans (half_lt_self hε),fun t ht => ?_⟩
  rw [abs_lt] at he
  rcases le_total t B with hi|hi
  · have ha := hu t ⟨ht,hi⟩
    unfold left
    rw [abs_lt,abs_lt]
    constructor <;> constructor <;> linarith only [ha,he,hε]
  refine ⟨?_,(hv _ hi).trans (by linarith only [hε])⟩
  have ha := abs_lt.mp (hv _ hi)
  unfold left at ha
  rw [abs_lt]
  constructor <;> linarith only [ha,he,hε]

theorem clocks (h : Focuses s) (hY : ∀ n, Solution s.P (Y n))
    (ha : Prescription.Asymptotic s.A Y s.g) (hK : IsCompact K) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d : Bool, ∀ b ∈ K, Close s (change s (hY n)) d b ε := by
  have hp : 0 < ε/4 := by positivity
  obtain ⟨B,hB,hb⟩ := h (3/(ε/4)) (by positivity)
  apply eventually_all.mpr
  intro d
  filter_upwards [expansion_strip hY ha hb,uniform hY ha d hK B hp] with i hi hu a ha'
  exact tail hB hε (bound s d a hB hp hb).2
    (bound (change s (hY i)) d a hB hp hi).2 (hu _ ha')

/-- Control of a finite record and of the endpoints for both kinds of observer. -/
def Stable (s : Model) (hY : ∀ n, Solution s.P (Y n)) :=
  ∀ K : Set Launch, IsCompact K → ∀ B ε : ℝ, 0 < ε →
  ∀ᶠ n in atTop, ∀ d : Bool, ∀ b ∈ K, Close s (change s (hY n)) d b ε ∧
    ∀ t ∈ Icc s.A B, ∃ w ≥ s.A,
      elapsed (change s (hY n)) d b w = elapsed s d b t ∧ |w-t| < ε ∧
      dist (signal (change s (hY n)) d b w) (signal s d b t) < ε

theorem stable (h : Focuses s) (hY : ∀ n, Solution s.P (Y n))
    (ha : Prescription.Asymptotic s.A Y s.g) : Stable s hY := by
  intro K hK B ε hε
  apply eventually_all.mpr
  intro d
  filter_upwards [clocks h hY ha hK hε,records hY ha d hK B hε] with n hn hr b hb
  exact ⟨hn d b hb,hr b hb⟩

end
end Tidal.ClockLimit
