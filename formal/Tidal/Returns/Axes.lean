import Tidal.Returns.Iteration

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Tidal.Frame Tides
variable {v L d D τ : ℝ}

open Chronicles Records
variable {J B : Set ℝ} {X M : Bool → ℝ}

structure PolarLaw (s : Model) (r : Reference) (C : ℝ) (X M : Bool → ℝ) : Prop where
  singles : ∀ i, Half s (X i) (M i) log ∧
    ∀ τ > 0, Half s (X i) (M i) (proper (Replica.left s (X i)) τ)
  merged : Chronicles.Rates (either s X M) (combined s X M) log
  blocks : GaussRecord (either s X M) (combined s X M)
  alternate : ∃ d a z N, Origin r.o C d a z N ∧ Interleaves s X M a
  pairs : ∃ L H : ℝ → ℝ, Dates (either s X M) L H ∧ ∀ ψ ε,
    Transits.Path r.o (r.line ψ) ε → Profile s ψ (either s X M) (combined s X M) L H

theorem copies (h : Represents r s.g) (ψ : ℝ → ℝ) : Copies s r ψ :=
  (eventually_ge_atTop r.o.a).mono fun _ ht => h.copy ht (.of_forall fun _ => ⟨fun _ => rfl,rfl,rfl⟩)

theorem polar_law (h : Represents r s.g) (hs : Generic.Survey r.o C)
    (hp : ∀ i, Latitude.Pole i (r.angle (X i))) (hm : ∀ i, 0 < M i) :
    PolarLaw s r C X M := by
  have hn (i) := h.normal (s := s) (X i)
  obtain ⟨ha,hr,hg⟩ := interleaves hs hn hp hm
  obtain ⟨L,H,hd,hh⟩ := windows hs hn hp hm
  exact ⟨fun i => half (hn i) hs (hp i) (hm i),hr,hg,ha,L,H,hd,
    fun ψ ε => hh ψ ε (copies h ψ)⟩

def positions (κ θ : ℝ) (i : Bool) := (Latitude.angle i-θ)/exp κ

theorem located (κ θ : ℝ) (i : Bool) :
    Latitude.Pole i (θ+exp κ*positions κ θ i) := by
  rw [positions,mul_div_cancel₀ _ (exp_pos _).ne',add_comm θ,sub_add_cancel]
  exact Latitude.at_pole i

theorem Initial.axes (h : Initial s o κ c θ) (hs : Generic.Survey o C)
    (hm : ∀ i, 0 < M i) :
    PolarLaw s (Returns.base o κ c θ) C (positions κ θ) M :=
  polar_law (represents h.radial) hs (located κ θ) hm

end
end Tidal.Returns
