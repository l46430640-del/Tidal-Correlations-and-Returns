import Tidal.Records.Crests
import Tidal.Replica.Proper

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

def events (s : Model) (γ : ℝ → ℝ) (m : Device) :=
  match m with
  | .curvature => passages s γ
  | .length _ => peaks s γ

def value (s : Model) (γ : ℝ → ℝ) (m : Device) :=
  match m with
  | .curvature => parameter s γ
  | .length b => decode s γ b

def Reads (s : Model) (r : Reference) (γ : ℝ → ℝ) (m : Device) :=
  Match r (m.events r.o (r.line γ)) (m.value r.o (r.line γ) Chronicles.rest)
    (events s γ m) (value s γ m)

theorem normal_pair (h : Normal s r x) (m : Device) : Reads s r (fun _ => x) m := by
  cases m with
  | curvature => exact Copies.pair (γ := fun _ => x) h
  | length b => exact peak_pair h b

def proper (Q : ℝ → ℝ) (τ T : ℝ) := log (log (τ/Q T))

def Scale (r : Reference) (Q : ℝ → ℝ) := ∀ τ > 0,
  Tendsto (fun t => proper Q τ (r.clock t)/log (r.o.T t)) atTop (𝓝 1)

theorem normal_scale (h : Normal s r x) (hs : Survey r.o C) :
    Scale r (Replica.left s x) := by
  intro τ hτ
  have hl : Tendsto (elapsedAt s r x) atTop (𝓝 (r.units s*stop s x)) :=
    (h.lifetime.1.comp r.late).const_mul _
  have hd := Chronicles.normal_time hs (mul_pos (r.positive s) hτ) (h.mono fun _ ht => ht.elapsed)
  apply hd.congr
  intro t
  rw [Summits.remaining,hl.limUnder_eq,elapsedAt,← mul_sub,
    mul_div_mul_left _ _ (r.positive s).ne']
  rfl

end
end Tidal.Records
