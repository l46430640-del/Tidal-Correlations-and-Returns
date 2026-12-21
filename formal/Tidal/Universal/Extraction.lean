import Tidal.Universal.Audience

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

/-- The extra guarantee uses the very same sequence of spacetimes as
the two area estimates. There is no momentum cutoff in this guarantee. -/
def Individual (r s : Model) (W : World) (U S : Set ℝ) (f : ℝ → ℝ) (ε : ℝ)
    (J H : Set ℝ) (V : Plane → Set Plane) :=
  (∀ x ∈ H, x ∈ J → Standing s W U S f ε x) ∧
  (∀ μ, ∀ q ∈ V μ, label r μ q ∈ J → Moving s W S f ε (label r μ q) μ q)

def Selects (s : Model) {X Y : ℕ → World} (hX : ∀ n, Solution s.P (X n))
    (hY : ∀ n, Solution s.P (Y n)) (Z : ℕ → World) (U : ℕ → Set ℝ) (a : Audience s.P) :=
  ∀ (I : ℕ → Set ℝ) (F : ℕ → ℝ → ℝ), (∀ j, Request (I j) (F j)) →
  ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) → ∀ M : ℕ → ℝ,
  ∀ J : ℕ → Set ℝ, (∀ j, IsClosed (J j) ∧ ContinuousOn (Prescription.tag (I j) (F j)) (J j)) →
  ∀ b : ℕ → ℕ, ∃ u : ℕ → ℕ, StrictMono u ∧
    Fits s (X := X ∘ u) (Y := Y ∘ u) (fun j => hX (u j)) (fun j => hY (u j))
      (Z ∘ u) (U ∘ u) I F δ M ∧
    ∀ j, b j ≤ u j ∧ Individual (change s (hX (u j))) (change s (hY (u j))) (Z (u j))
      (U (u j)) (I j) (F j) (error δ j) (J j) (a.normal (u j)) (a.launch (u j))

theorem extract (h : Fits s hX hY Z U I F δ M)
    (hr : Recurrent s.P I F) (hb : Uniform s hX) :
    ∃ a : Audience s.P, Selects s hX hY Z U a := by
  obtain ⟨a,ha⟩ := audience h
  refine ⟨a,?_⟩
  intro A g hg η hη L J hJ b
  let V (j n : ℕ) := Step (change s (hX n)) (change s (hY n))
    (Z n) (U n) (A j) (g j) j (size s.P L j) (error η j) ∧ b j ≤ n ∧
    Individual (change s (hX n)) (change s (hY n)) (Z n) (U n) (A j) (g j)
      (error η j) (J j) (a.normal n) (a.launch n)
  suffices hs : ∀ j k, ∃ n ≥ k, V j n by
    obtain ⟨u,hu,hh⟩ := increasing hs
    exact ⟨u,hu,fun j => (hh j).1,fun j => (hh j).2⟩
  intro j k
  have hε : 0 < error η j := lt_min (hη j) (Prescription.tol_pos j)
  obtain ⟨D,hD,hd⟩ := hb (size s.P L j)
  obtain ⟨ρ,hρ,ht⟩ := allowance hε hD
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max k j)).and ((Prescription.late s.P (size s.P L j)).and
      (Prescription.tol_zero.eventually (ge_mem_nhds (half_pos hε)))))
  obtain ⟨n,hn,K,hi,hK,hp⟩ := hr _ _ (hg j) _ (hJ j).1 (hJ j).2 _ _ (half_pos hε) hρ (max m (b j))
  obtain ⟨h₀,h₁,h₂⟩ := hm n (max_le_iff.mp hn).1
  obtain ⟨hv,hw⟩ := ht _ hK
  have he : error δ n ≤ error η j / 2 := (min_le_right ..).trans h₂
  refine ⟨n,(max_le_iff.mp h₀).1,transfer (h n) (le_max_of_le_right h₁)
    (max_le_iff.mp h₀).2 hε he (hd n) hv hw hp,(max_le_iff.mp hn).2,?_,?_⟩
  · exact fun x hx hu => (hp x (hi ⟨hu,a.labels n hx⟩)).standing he ((ha n).1 x hx)
  exact fun μ q hq hu => (hp _ (hi ⟨hu,(Voyage.represented s.period _).1⟩)).moving he
    ((ha n).2 μ q hq)

end
end Tidal.Universal
