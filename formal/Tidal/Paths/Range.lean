import Tidal.Paths.Attainment
import Tidal.Paths.Fraction

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

variable {y z : ℝ} {g : ℝ → ℝ}

variable {p q ρ : ℝ}

def bin (s : Model) (x : ℝ → ℝ) (B : Set ℝ) :=
  Transits.samples (Records.passages s x) (Records.parameter s x) B

def Rates (s : Model) (a : ℝ) (γ : Route) (ρ : ℝ) :=
  ∀ c > (0:ℝ), ∀ u v : ℝ, 1 ≤ u → u ≤ v →
    ∀ B : Set ℝ, Ioo u v ⊆ B → B ⊆ Icc u v →
      Latitude.Frequency (bin s (γ.label a) B)
        (Records.proper (γ.remaining s a) c) (6*(log v-log u)/π^2*ρ)

/-- At one transverse position, all the same curvature events can
be timed at any fixed fraction of their normal rate, simultaneously
in every bin and in every unit of proper time. -/
theorem achieves (h : Normal s r y) (hy : sin (r.angle y) ≠ 0)
    (hs : Generic.Survey r.o C) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    ∃ a γ, Timelike γ s a ∧ γ.T = id ∧ γ.x = (fun _ => y) ∧ Rates s a γ ρ := by
  obtain ⟨p,hp,q,hq,hr⟩ := choice hρ.1 hρ.2
  obtain ⟨a,γ,ht,hi,hx,hf⟩ := operate h hp hq
  have he : γ.label a = fun _ => y := by ext; simp [Route.label,hx]
  have hh := ((Records.normal hs hy h).1 .curvature).clock 1 one_pos
  refine ⟨a,γ,ht,hi,hx,?_⟩
  intro c hc u v hu hv B hB hB'
  rw [he]
  exact fraction (displayed h) hp hq hf hr hc (hh u v hu hv _ hB hB')

theorem Timelike.upper (h : Timelike γ s a) (hc : Cylinder s r E J)
    (hs : Generic.Survey r.o C) (hj : IsCompact J) (ho : ∀ y ∈ J, sin (r.angle y) ≠ 0)
    (hv : ∀ᶠ i in atTop, γ.x i ∈ J) (hw : 0 < c) (hu : 1 ≤ u) (huv : u ≤ v) {B : Set ℝ}
    (hB : Ioo u v ⊆ B) (hB' : B ⊆ Icc u v) :
    AtMost (bin s (γ.label a) B) (Records.proper (γ.remaining s a) c)
      (6*(log v-log u)/π^2) :=
  h.toRuns.upper h.clock hc hs hj ho hv hw hu huv hB hB'

end
end Tidal.Paths
