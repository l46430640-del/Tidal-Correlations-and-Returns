import Tidal.Prescription.Consequence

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
open scoped ContDiff ENat
variable {n₀ : ℕ} {g' : World}
abbrev Asymptotic (A : ℝ) (Y : ℕ → World) (g : World) :=
  Approaches atTop A (fun n => full (Y n)) (full g)

theorem reflexive (g : World) (A : ℝ) : Asymptotic A (fun _ => g) g := by
  intro k ε hε
  exact .of_forall fun _ x i j _ => by simp [hε.le]

theorem triangle (hg : Solution P g) (hG : Solution P G) (h₀ : Solution P g')
    (h₁ : Close k A ε (full G) (full g')) (h₂ : Close k A d (full g') (full g)) :
    Close k A (ε+d) (full G) (full g) := by
  intro x i j hj
  have hs {g : World} (h : Solution P g) :
      ContDiffAt ℝ ∞ (Regularity.trace (full g) A i) x :=
    ((contDiff_pi.mp (sol h).smooth i).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have he := (abs_add_le ..).trans (add_le_add (h₁ x i j hj) (h₂ x i j hj))
  rw [iteratedDeriv_sub (Takeoff.grade (hs hG) j) (Takeoff.grade (hs h₀) j),
    iteratedDeriv_sub (Takeoff.grade (hs h₀) j) (Takeoff.grade (hs hg) j),
    sub_add_sub_cancel] at he
  rwa [iteratedDeriv_sub (Takeoff.grade (hs hG) j) (Takeoff.grade (hs hg) j)]

theorem diagonal (hg : Solution P g) (hX : ∀ n, Solution P (X n)) (hY : ∀ n, Solution P (Y n))
    (h : Asymptotic A X g)
    (hh : ∀ n, Close n A (tol n) (full (Y n)) (full (X n))) :
    Asymptotic A Y g := by
  intro k ε hε
  filter_upwards [eventually_ge_atTop k,h k _ (half_pos hε),
    tol_zero.eventually (ge_mem_nhds (half_pos hε))] with n hn h₀ he
  exact (triangle hg (hY n) (hX n) ((hh n).lower hn) h₀).relax (by linarith)

structure Approximation (P A : ℝ) (g : World) (Y : ℕ → World) (E₀ : ℕ → Set ℝ) : Prop where
  solutions : ∀ n, Solution P (Y n)
  convergence : Asymptotic A Y g
  arcs : ∀ n, Arcs (E₀ n)
  inside : ∀ n, E₀ n ⊆ Ico 0 P
  physics : ∀ n, Kasner (Y n) (E₀ n)

def Correct (P : ℝ) (X Y : ℕ → World) (E₀ : ℕ → Set ℝ) (f : ℝ → ℝ) :=
  ∀ᵐ x ∂volume, x ∈ Ico 0 P →
    ((f x = 0 ∧ ∀ᶠ n in atTop, Tail (X n) (Y n) (fun _ => x)) ∨
      (1 ≤ f x ∧ (∀ᶠ n in atTop, x ∈ E₀ n) ∧
        Tendsto (fun n => parameter (Y n) x) atTop (𝓝 (f x))))

def Regular (P A : ℝ) (g : World) :=
  ∃ o κ c θ C, Radial o κ c θ P g ∧ Generic.Survey o C ∧ clock o κ o.a = A

theorem sequence (hX : ∀ n, Regular P A (X n))
    (hf : Profile f) (hp : 0 < P) (hΞ : 0 < Ξ) :
    ∃ (Y : ℕ → World) (E₀ : ℕ → Set ℝ), ∃ (hx : ∀ n, Solution P (X n)) (hy : ∀ n, Solution P (Y n)),
      ∀ n, Trial (hx n) (hy n) hp hΞ A (size P n) (tol n) n f (E₀ n) := by
  choose o κ c θ C hg ho he using hX
  have h (n : ℕ) : ∃ G F, ∃ hG : Solution P G,
      Trial (hg n).toSolution hG hp hΞ A (size P n) (tol n) n f F := by
    rw [← he n]
    exact trial (ho n) (hg n) hf hΞ (le_max_left ..) (tol_pos n) n
  choose Y E₀ hy hh using h
  exact ⟨Y,E₀,fun n => (hg n).toSolution,hy,hh⟩

end
end Tidal.Prescription
