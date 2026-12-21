import Tidal.ClockLimit.Time
import Tidal.Endpoint.Continuous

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

def expansion (K : ℝ) (v : Preserve.Data) := Endpoint.L (Preserve.sensor v)/Preserve.lapse K v

theorem expansion_eq (s : Model) (p : Point) :
    expansion s.K (Preserve.read s p) = s.theta p := by
  rw [Model.theta,s.sum_reading,expansion,Preserve.sensor_eq]
  rfl

theorem expansion_continuous (s : Model) : Continuous (expansion s.K) :=
  (Endpoint.L_continuous.comp Preserve.smooth_sensor.continuous).div
    (Preserve.smooth_lapse s.K).continuous (fun v => (Preserve.lapse_pos s v).ne')

theorem expansion_strip (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    {k : ℝ} (h : ∀ x ∈ Icc 0 s.P, k < s.theta (A,x)) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc 0 s.P, k < (change s (hY n)).theta (A,x) := by
  let K := ({A} : Set ℝ) ×ˢ Icc 0 s.P
  have hc : IsCompact K := isCompact_singleton.prod isCompact_Icc
  suffices H : ∀ᶠ n in atTop, ∀ p ∈ K, (change s (hY n)).theta p ∈ Ioi k from
    H.mono fun n hi x hx => hi (A,x) ⟨rfl,hx⟩
  apply Regularity.preserve hc (ψ := s.theta)
  · intro z _
    have hh : Tendsto (fun w : ℕ × Point => expansion s.K (Preserve.read (change s (hY w.1)) w.2))
        (atTop ×ˢ 𝓝 z) (𝓝 (expansion s.K (Preserve.read s z))) :=
      (expansion_continuous s).continuousAt.tendsto.comp (readings hY ha tendsto_fst tendsto_snd)
    rw [expansion_eq] at hh
    exact hh.congr
      (fun w => expansion_eq (change s (hY w.1)) w.2)
  rintro ⟨a,x⟩ ⟨ha,hx⟩
  change a = A at ha
  subst a
  exact lt_mem_nhds (h x hx)

/-- Arbitrarily large lower bounds for the expansion on some area slices suffice.
No information about the perturbed solution at zero area is assumed. -/
def Focuses (s : Model) :=
  ∀ k > (0:ℝ), ∃ A ≥ s.A, ∀ x ∈ Icc 0 s.P, k < s.theta (A,x)

end
end Tidal.ClockLimit
