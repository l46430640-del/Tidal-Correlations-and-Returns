import Tidal.Insertion.Trial
import Tidal.Prescription.Result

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

def Free (P : ℝ) (X G₀ : ℕ → World) (a₀ : ℕ → ℝ → ℝ) (q : ℝ) :=
  (q = 0 ∧ ∀ᶠ n in atTop, Stays P (X n) (G₀ n) (a₀ n)) ∨
    (Realized G₀ a₀ q ∧ Tracks G₀ a₀ (fun _ => q))

theorem free (h : ∀ᶠ n in atTop, Routed P (X n) (G₀ n) (a₀ n) q (tol n)) :
    Free P X G₀ a₀ q := by
  by_cases hu : q = 0
  · exact .inl ⟨hu,h.mono fun _ hn =>
      (hn.resolve_right (fun he => by linarith only [hu,he.1])).2⟩
  have ht : Tracks G₀ a₀ (fun _ => q) := by
    filter_upwards [h] with n hn
    obtain ⟨_,v,hv,hv'⟩ := hn.resolve_left fun hh => hu hh.1
    rw [(final_eq hv).1]
    exact ⟨hv,hv'⟩
  exact .inr ⟨ht.limit tendsto_const_nhds,ht⟩

def Assigned (X : ℕ → World) (h : Solution P g) (hG : ∀ i, Solution P (G₀ i))
    (hp : 0 < P) (hΞ : 0 < Ξ) (A : ℝ) (f : ℝ → ℝ) :=
  ∀ μ, ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
    Free P X G₀ (fun i => Prescription.path (hG i) hp hΞ A μ p)
      (f (Prescription.origin h hp hΞ A μ p))

theorem Assigned.marked (ha : Assigned X h hG hp hΞ A f) (hb : Start P b₀) (μ : Plane) :
    ∀ᵐ p ∂volume, p ∈ Pilot.cell P 0 →
      Free P X G₀ (fun i => Prescription.path (hG i) hp hΞ A μ (Prescription.launch b₀ μ p))
        (f (Prescription.origin h hp hΞ A μ (Prescription.launch b₀ μ p))) :=
  relabel (ha μ) (Marked.measurable hb μ)

theorem asymptotic (ha : ∀ i, Close i A (tol i) (full (G₀ i)) (full g)) :
    Asymptotic A G₀ g := by
  intro k e he
  filter_upwards [eventually_ge_atTop k,tol_zero.eventually (ge_mem_nhds he)] with i hi hε
  exact ((ha i).lower hi).relax hε

/-- One sequence for all normals and, at each fixed pair of Killing
momenta, almost every geodesic. Zero denotes a retained radial history.
The labels here refer to the original homogeneous solution. -/
theorem sequence (hg : Homogeneous.Branch P g) (hp : 0 < P) (hΞ : 0 < Ξ)
    (hf : Profile f) (A : ℝ) :
    ∃ (X G₀ : ℕ → World) (K : ℕ → Set ℝ), ∃ H : Approximation P A g G₀ K,
      (∀ n, Source P (X n)) ∧ (∀ b, Start P b → Marked.Converges atTop A Ξ b G₀ g) ∧
      Correct P X G₀ K f ∧ Assigned X hg.toSolution H.solutions hp hΞ A f ∧
      ∀ n, volume {x ∈ Ico 0 P | ¬Successful (X n) (G₀ n) (K n) x (f x) (tol n)} ≤
        ENNReal.ofReal (tol n) := by
  choose X G₀ K hG hs using fun n =>
    trial hg hp hΞ hf (show P ≤ size P n by exact le_max_left ..) (tol_pos n) n A
  have hh := asymptotic fun n => (hs n).accuracy
  have ht := fun n => (hs n).normals
  refine ⟨X,G₀,K,⟨hG,hh,fun n => (hs n).arcs,fun n => (hs n).inside,fun n => (hs n).physics⟩,
    fun n => (hs n).source,fun _ hb => Marked.geometry hp hΞ hg.toSolution hb hG hh,
    normals ht,fun μ => ?_,ht⟩
  have hm := passengers (P := P) (μ := μ) (U := fun n p =>
    Routed P (X n) (G₀ n) (Prescription.path (hG n) hp hΞ A μ p)
      (f (Prescription.origin hg.toSolution hp hΞ A μ p)) (tol n))
    (fun n hμ => (hs n).flights μ hμ)
  exact hm.mono fun _ hh hc => free (hh hc)

end
end Tidal.Insertion
