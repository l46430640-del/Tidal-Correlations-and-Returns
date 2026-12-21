import Tidal.Prescription.Scope
import Tidal.Marked.Length

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prescription
noncomputable section
open scoped NNReal

open Real Mosaic
open scoped ENNReal
variable {P x y z κ θ ε w r d : ℝ} {f : ℝ → ℝ} {S U K J : Set ℝ} {e : ℝ≥0∞}
  {N : ℕ} {i j : Fin N}
variable {u : Option (Set ℝ)} {q : ℝ} {a b : Fin N → ℝ} {Z : Fin N → Option (Set ℝ)}
open Quadrature Reduced Pilot Island Landing
variable {g G : World} {W : Fin N → World} {D : Fin N → Set ℝ} {T : Fin N → ℝ}
  {o : Turn.Orbit} {s c δ B M A : ℝ} {R : ℝ → ℝ} {m : Charge} {p : Plane}
  {α : Plane → Plane} {β : ℝ → Plane} {n : ℤ} {L : Set Plane}
open Regularity
variable {μ : Plane} {Ξ E Λ C : ℝ} {F : Set ℝ} {k : ℕ}
variable {v : ℝ → ℝ} {l : ℕ → ℝ} {X Y : ℕ → World}
  {α₀ : ℕ → ℝ → ℝ} {E₀ : ℕ → Set ℝ}
variable {hp : 0 < P} {hΞ : 0 < Ξ} {hX : ∀ n, Solution P (X n)} {hY : ∀ n, Solution P (Y n)}
variable {b₀ : Marked.Base} {hg : Solution P g}

/-- The same exceptional sets of normal labels give the length conclusion
for the original and the changing measures on the marked slice. -/
structure Physical (P A Ξ : ℝ) (g : World) (Y : ℕ → World) (F : ℕ → Set ℝ) : Prop where
  approximation : Approximation P A g Y F
  convergence : ∀ b, Start P b → Marked.Converges atTop A Ξ b Y g
  initial : ∀ b, Start P b →
    Tendsto (fun n => Marked.fraction P A Ξ b g (F n)) atTop (𝓝 1)
  perturbed : ∀ b, Start P b →
    Tendsto (fun n => Marked.fraction P A Ξ b (Y n) (F n)) atTop (𝓝 1)

theorem Approximation.physical (h : Approximation P A g Y E₀) (hp : 0 < P)
    (hΞ : 0 < Ξ) (hg : Solution P g) (ht : Targeted P Y E₀ f) :
    Physical P A Ξ g Y E₀ := by
  have hm (i) : MeasurableSet (E₀ i) := by
    obtain ⟨_,a,b,he⟩ := h.arcs i
    rw [he]
    exact MeasurableSet.iUnion fun _ => measurableSet_Icc
  have he : ∀ᵐ x ∂volume, x ∈ Ico 0 P → ∀ᶠ i in atTop, x ∈ E₀ i :=
    ht.mono fun _ hx hc => (hx hc).1
  have hc := fun b (hb : Start P b) => Marked.geometry hp hΞ hg hb h.solutions h.convergence
  exact ⟨h,hc,fun _ hb =>
    (Marked.geometry hp hΞ hg hb (fun _ => hg) (reflexive g A)).fraction hp hΞ hm he,
    fun b hb => (hc b hb).fraction hp hΞ hm he⟩

abbrev launch (b : Marked.Base) (μ p : Plane) :=
  translate (fun x => Marked.pairing μ (fun i => b i x)) p

theorem Regular.position (h : Regular P A g) (hg : Solution P g)
    (hp : 0 < P) (hΞ : 0 < Ξ) (μ p : Plane) :
    ∃ x : ℝ, Tendsto (path hg hp hΞ A μ p) atTop (𝓝 x) ∧
      origin hg hp hΞ A μ p = Voyage.representative hp x := by
  obtain ⟨o,κ,c,θ,C,hr,ho,rfl⟩ := h
  obtain ⟨R,hh⟩ := hr.travel (Exposure.regular ho)
  have hm : 0 < (charge Ξ μ).twist := hΞ
  exact ⟨_,(Voyage.destination hr hm hh (Voyage.follows hg hp hm _ p)).1,rfl⟩

theorem typical_data (T κ c θ : ℝ) (hP : exp κ*P = 2*π) :
    ∀ᵐ z ∂volume, 0 < z 2 →
      ∃ o : Turn.Orbit, ∃ g, o.a = 0 ∧ Turn.State.chart o 0 = Generic.initial T z ∧
        Radial o κ c θ P g ∧ Regular P (T+κ) g := by
  filter_upwards [Generic.radial T] with z hz hn
  obtain ⟨⟨o,ha,he⟩,C,_,hh⟩ := hz hn
  obtain ⟨g,hr⟩ := Reduced.radial hP o c θ
  have ht : o.T 0 = T := congrFun he 0
  exact ⟨o,g,ha,he,hr,o,κ,c,θ,C,hr,hh o ha he,by rw [ha,clock,ht]⟩

theorem limits (h : Regular P A g) (hg : Solution P g) (hf : Profile f)
    (hp : 0 < P) (hΞ : 0 < Ξ) :
    ∃ (Y : ℕ → World) (E₀ : ℕ → Set ℝ), ∃ H : Approximation P A g Y E₀,
      (∀ b, Start P b → Marked.Converges atTop A Ξ b Y g) ∧
        Correct P (fun _ => g) Y E₀ f ∧
        ∀ b, Start P b → ∀ μ, ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
          let q := f (origin hg hp hΞ A μ (launch b μ p))
          let α := fun n => path (H.solutions n) hp hΞ A μ (launch b μ p)
          (q = 0 ∧ ∀ᶠ n in atTop, Tail g (Y n) (α n)) ∨ Realized Y α q := by
  obtain ⟨Y,F,H,hc,hm,_⟩ := typical hg h hf hp hΞ
  exact ⟨Y,F,H,fun _ hb => Marked.geometry hp hΞ hg hb H.solutions H.convergence,hc,
    fun _ hb μ => hm.shift hg μ (Marked.measurable hb μ)⟩

end
end Tidal.Prescription
