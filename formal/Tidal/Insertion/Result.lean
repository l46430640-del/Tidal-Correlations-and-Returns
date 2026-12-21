import Tidal.Insertion.Arc

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
open Homogeneous
variable {w : Turn.State} {ν : ℝ}
open Landing Horizon Regularity
variable {C a b D δ : ℝ} {R : ℝ → ℝ} {V : World}
open Mosaic
variable {N : ℕ} {l h : Fin N → ℝ} {i : Fin N} {Y : Fin N → World}
  {Z : Fin N → Option (Set ℝ)} {U : Fin N → Set ℝ} {T : Fin N → ℝ} {J : Set ℝ}
  {α β : ℝ}
open Pilot Island
open scoped ENNReal
variable {p₀ : Plane} {γ : ℝ → Plane} {n : ℤ} {M : ℝ} {u₀ : ℝ → ℝ}
open Prescription
variable {Φ : Plane → ℝ → Plane} {f : ℝ → ℝ} {K S : Set ℝ} {q : ℝ} {μ : Plane}
  {Ξ : ℝ} {hp : 0 < P} {hΞ : 0 < Ξ}
variable {X G₀ : ℕ → World} {a₀ : ℕ → ℝ → ℝ} {K₀ : ℕ → Set ℝ} {hG : ∀ i, Solution P (G₀ i)}
  {h : Solution P g} {b₀ : Marked.Base}
variable {d₀ : ℕ → ℝ}

theorem Split.arcs (h : Split P A d g G W) :
    2*d < P-2*d ∧ d/32 < d/16 ∧ Disjoint (large P d) (quiet d) ∧
    large P d ⊆ Ioo 0 P ∧ quiet d ⊆ Ioo 0 P := by
  have hd := h.margin
  have hp := h.wide
  refine ⟨by linarith,by linarith,Set.disjoint_left.mpr fun _ hx hy => ?_,fun _ hx => ?_,
    fun _ hx => ?_⟩
  · linarith [hx.1,hy.2]
  all_goals constructor <;> linarith [hx.1,hx.2]

theorem covered (hd : Tendsto d₀ atTop (𝓝 0)) (hx : x ∈ Ioo 0 P) :
    ∀ᶠ n in atTop, x ∈ large P (d₀ n) := by
  filter_upwards [hd.eventually (ge_mem_nhds (half_pos hx.1)),
    hd.eventually (ge_mem_nhds (half_pos (sub_pos.mpr hx.2)))] with n h₁ h₂
  exact ⟨by linarith,by linarith⟩

/-- The same connected arc has asymptotically full initial length for
the background and the converging metrics. Every interior label belongs
to it eventually. A separate positive arc retains the homogeneous solution. -/
theorem start (hg : Homogeneous.Branch P g) (hp : 0 < P) (hΞ : 0 < Ξ) (A : ℝ) :
    ∃ (X G₀ : ℕ → World) (d : ℕ → ℝ), (∀ i, Split P A (d i) g (X i) (G₀ i)) ∧
      Tendsto d atTop (𝓝 0) ∧ Asymptotic A G₀ g ∧
      ∀ b, Start P b → Marked.Converges atTop A Ξ b G₀ g ∧
        Tendsto (fun n => Marked.fraction P A Ξ b g (large P (d n))) atTop (𝓝 1) ∧
        Tendsto (fun n => Marked.fraction P A Ξ b (G₀ n) (large P (d n))) atTop (𝓝 1) := by
  let d (n : ℕ) := min (P/8) (tol n)
  have hd (n) : 0 < d n := lt_min (by positivity) (tol_pos n)
  have hw (n) : 4*d n < P := by
    linarith only [hp,show d n ≤ P/8 from min_le_left ..]
  have hh : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun n => (hd n).le) (fun _ => min_le_right ..) tol_zero
  choose X G₀ hs ha using fun n => split hg (hd n) (hw n) (tol_pos n) A n
  have ht := asymptotic ha
  have hm (i) : MeasurableSet (large P (d i)) := measurableSet_Icc
  have hc : ∀ᵐ x ∂volume, x ∈ Ico 0 P → ∀ᶠ n in atTop, x ∈ large P (d n) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx he
    exact covered hh ⟨he.1.lt_of_ne (Ne.symm hx),he.2⟩
  refine ⟨X,G₀,d,hs,hh,ht,fun b hb => ?_⟩
  have hu := Marked.geometry hp hΞ hg.toSolution hb (fun i => (hs i).solution) ht
  exact ⟨hu,(Marked.geometry hp hΞ hg.toSolution hb (fun _ => hg.toSolution)
    (reflexive g A)).fraction hp hΞ hm hc,hu.fraction hp hΞ hm hc⟩

theorem prescribe (hg : Homogeneous.Branch P g) (hp : 0 < P) (hΞ : 0 < Ξ)
    (hs : NullMeasurableSet S volume) (hf : AEMeasurable f volume)
    (hq : ∀ x, 1 ≤ f x) (A : ℝ) :
    ∃ (X G₀ : ℕ → World) (K : ℕ → Set ℝ), ∃ H : Approximation P A g G₀ K,
      (∀ n, Source P (X n)) ∧ Correct P X G₀ K (tag S f) ∧
      ∀ b, Start P b → Marked.Converges atTop A Ξ b G₀ g ∧
        ∀ μ, ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
          Free P X G₀ (fun i => Prescription.path (H.solutions i) hp hΞ A μ (Prescription.launch b μ p))
            (tag S f (Prescription.origin hg.toSolution hp hΞ A μ (Prescription.launch b μ p))) := by
  obtain ⟨X,G₀,K,H,h₀,h₁,h₂,h₃,_⟩ := sequence hg hp hΞ (tag_profile hs hf hq) A
  exact ⟨X,G₀,K,H,h₀,h₂,fun _ hb => ⟨h₁ _ hb,h₃.marked hb⟩⟩

end
end Tidal.Insertion
