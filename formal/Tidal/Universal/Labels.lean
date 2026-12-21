import Tidal.Universal.Selection

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Universal
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}
open Arrivals

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

variable {Y X Z : ℕ → World} {U I : ℕ → Set ℝ} {F : ℕ → ℝ → ℝ}
  {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}
  {δ M : ℕ → ℝ}

variable {f₀ : ℝ → ℝ} {K : Set ℝ} {ρ : ℝ} {n : ℕ}

theorem lift (h : Includes s L B)
    (hh : ∀ μ, ‖μ‖ ≤ B → Voyage.Density s.P B D
      (Prescription.origin s.solution s.period s.positive s.A μ)) :
    Bounded s L D := by
  intro μ hμ S
  let η := Prescription.origin s.solution s.period s.positive s.A μ
  apply le_trans _ (((Pilot.translation (Marked.measurable s.initial μ)).measure_preimage_le
    {p ∈ Voyage.range s.P B | η p ∈ S}).trans (hh μ (hμ.trans h.range) S))
  exact measure_mono fun p hp => ⟨h.shifts μ hμ p hp.1,hp.2⟩

theorem constant (h : Homogeneous.Branch s.P s.g) :
    Uniform s (X := fun _ => s.g) (fun _ => s.solution) := by
  intro L
  obtain ⟨B,hB⟩ := cover s L
  obtain ⟨a,b,hr⟩ := h.roots
  refine ⟨B,s.period.le.trans hB.width,fun _ => lift hB (fun μ _ => ?_)⟩
  exact h.labels hr s.period (show 0 < (Reduced.charge s.K μ).twist from s.positive) s.A B

def Capped (P A : ℝ) (W : World) (C : ℝ) :=
  ∃ (o : Turn.Orbit) (κ c θ R : ℝ), Reduced.Radial o κ c θ P W ∧ Generic.Survey o R ∧
    Landing.clock o κ o.a = A ∧ Impulse.cap o κ c ≤ C

theorem Capped.regular (h : Capped P a W C) : Prescription.Regular P a W := by
  obtain ⟨o,κ,c,θ,R,hg,hs,he,_⟩ := h
  exact ⟨o,κ,c,θ,R,hg,hs,he⟩

theorem regular (h : ∀ n, Capped s.P s.A (X n) C) (hX : ∀ n, Solution s.P (X n)) :
    Uniform s hX := by
  intro L
  obtain ⟨B,hB⟩ := cover s L
  let M := max C (max B s.K⁻¹)
  refine ⟨Impulse.box M B,by unfold Impulse.box; positivity,fun n => ?_⟩
  apply lift (s := change s (hX n)) (B := B) ⟨hB.width,hB.range,hB.shifts⟩
  intro μ hμ
  have hb : B ≤ M := le_trans (le_max_left ..) (le_max_right ..)
  have he (i) : |μ i| ≤ M := (norm_le_pi_norm μ i).trans (hμ.trans hb)
  have hm : Impulse.Fixed (Reduced.charge s.K μ) M :=
    ⟨s.positive,le_trans (le_max_right ..) (le_max_right ..),he 0,he 1⟩
  obtain ⟨o,κ,c,θ,R,hg,hs,ha,hc⟩ := h n
  obtain ⟨_,hr⟩ := hg.travel (Exposure.regular hs)
  have hd := Voyage.density hg (Impulse.limit (hc.trans (le_max_left C (max B s.K⁻¹)))) hm hr B
  rw [ha] at hd
  exact hd

end
end Tidal.Universal
