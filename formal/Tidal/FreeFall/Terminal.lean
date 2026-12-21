import Tidal.FreeFall.Interior

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

open Axis
variable {α : ℝ → ℝ} {v : Velocity}

open Replica
variable {z : Reference} {C τ : ℝ} {w : Turn.Orbit}

variable {J K : Set ℝ} {G W : World}

structure Terminal (s : Model) (J : Set ℝ) : Prop where
  speeds : Island.Ends s.g J
  shape : TendstoUniformlyOn (fun t x => s.pi (t,x))
    (fun x => Endpoint.exponents (Island.parameter s.g x)) atTop J
  matrix : TendstoUniformlyOn (fun t x => s.tidal (t,x))
    (fun x => Endpoint.diagonal (Island.parameter s.g x)) atTop J
  positive : ∀ x ∈ J, 0 < √(8*Ranks.Kasner (Island.parameter s.g x)/27)
  electric : TendstoUniformlyOn (fun t x => Endpoint.strength Complex.re (s.tidal (t,x)))
    (fun x => √(8*Ranks.Kasner (Island.parameter s.g x)/27)) atTop J
  magnetic : TendstoUniformlyOn (fun t x => Endpoint.strength Complex.im (s.tidal (t,x)))
    (fun _ => 0) atTop J
  defined : ∀ᶠ t in atTop, ∀ x ∈ J, s.scalar (t,x) ≠ 0
  speciality : TendstoUniformlyOn (fun t x => s.index (t,x))
    (fun x => (Ranks.Kasner (Island.parameter s.g x):ℂ)) atTop J

theorem defined (h : Matrix.trace (Endpoint.tidal (Island.reading s.g t x)^2) ≠ 0) :
    s.scalar (t,x) ≠ 0 := by
  rw [s.scalar_eq,s.tidal_eq]
  have hu : (s.theta (t,x):ℂ) ≠ 0 := by exact_mod_cast (s.positive_expansion _).ne'
  exact mul_ne_zero (pow_ne_zero _ hu) h

theorem terminal (h : Island.Kasner s.g J) : Terminal s J := by
  refine ⟨h.terminal,?_,?_,h.positive,?_,?_,?_,?_⟩
  · simp_rw [s.pi_eq]; exact h.expansion_limit
  · simp_rw [s.tidal_eq]; exact h.full_limit
  · simp_rw [s.tidal_eq]; exact h.electric_limit
  · simp_rw [s.tidal_eq]; exact h.magnetic_limit
  · exact h.defined.mono fun _ ht x hx => defined (ht x hx)
  · simp_rw [s.index_eq]; exact h.speciality

structure Settles (s : Model) (α : ℝ → ℝ) (x : ℝ) : Prop where
  ordered : 1 < x
  destination : ∃ y, Tendsto α atTop (𝓝 y)
  rate : Tendsto (deriv (Island.height s.g α)) atTop (𝓝 (2*x))
  grows : ∃ B, StrictMonoOn (fun t => s.U (t,α t)) (Ici B)
  defined : ∀ᶠ t in atTop, s.scalar (t,α t) ≠ 0
  index : Tendsto (fun t => s.index (t,α t)) atTop (𝓝 (Ranks.Kasner x:ℂ))

theorem settles (h : Island.Fall s.g α x) : Settles s α x := by
  refine ⟨h.ordered,h.limit,h.rate,?_,h.defined.mono (fun _ ht => defined ht),?_⟩
  · have he : (fun t => s.U (t,α t)) = Island.length s.g α := by
      funext t
      rw [← Real.sqrt_sq (s.Upos _).le,Model.U,sq,← exp_add,add_halves]; rfl
    rw [he]
    exact h.grows
  simp_rw [s.index_eq]
  exact h.scalar

end
end Tidal.FreeFall
