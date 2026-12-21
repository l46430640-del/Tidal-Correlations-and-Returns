import Tidal.ClockLimit.Infinity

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

theorem comoving (s : Model) (b : Launch) (t : ℝ) :
    let v := tangentAt s b.1 b.2 t
    ∀ i j, signal s true b t i j =
      s.rest (t,track s b.1 b.2 t) (Boost.boost v) i j := by
  let v := tangentAt s b.1 b.2 t
  have hv : v.unit := FreeFall.boost ..
  have he : Gauge.Ortho (Boost.boost v) := Boost.orthonormal hv
  intro u i j
  change signal s true b t i j = s.rest (t,track s b.1 b.2 t) (Boost.boost v) i j
  rw [signal,(flight ..).2,s.transform _ he,Gauge.boost_timed hv,Gauge.parity,if_pos (Gauge.proper hv)]
  rfl

def onCircle (s : Model) (hY : ∀ n, Solution s.P (Y n)) :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ b : Launch, b.2 0 ∈ Icc 0 s.P →
    ∀ d : Bool, Close s (change s (hY n)) d b ε

theorem all (h : Focuses s) (hY : ∀ n, Solution s.P (Y n))
    (ha : Prescription.Asymptotic s.A Y s.g) : onCircle s hY := by
  intro ε hε
  let p : ℝ → Launch := fun x => (0,pair x 0)
  have hp : Continuous p := by
    refine continuous_const.prodMk (continuous_pi fun i => ?_)
    fin_cases i <;> simp [pair] <;> fun_prop
  filter_upwards [all_launches h hY ha hε,clocks h hY ha
    ((isCompact_Icc (a := 0) (b := s.P)).image hp) hε] with n hf hn b hb d
  cases d
  · have ha' := hn false (p (b.2 0)) (mem_image_of_mem p hb)
    have hx : (p (b.2 0)).2 0 = b.2 0 := rfl
    simp only [Close,left,lifetime,elapsed,Bool.false_eq_true,↓reduceIte,hx] at ha' ⊢
    exact ha'
  exact hf b hb

theorem observation (h : Focuses s) (hY : ∀ n, Solution s.P (Y n))
    (ha : Prescription.Asymptotic s.A Y s.g) :
    Stable s hY ∧ onCircle s hY := ⟨stable h hY ha,all h hY ha⟩

end
end Tidal.ClockLimit
