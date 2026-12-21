import Tidal.Insertion.Route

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

def increment (g : World) (Ξ A E : ℝ) (μ : Plane) :=
  bend g (Reduced.charge Ξ μ) E - bend g (Reduced.charge Ξ μ) A

theorem ceiling (g : World) (Ξ A E B : ℝ) :
    ∃ b : ℝ, ∀ μ, ‖μ‖ ≤ B → |increment g Ξ A E μ| ≤ b := by
  have hc : Continuous (increment g Ξ A E) := by
    unfold increment
    simp only [bend,Reduced.charge]
    fun_prop
  obtain ⟨b,hb⟩ := (isCompact_closedBall (0 : Plane) B).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨b,fun μ hμ => hb μ (by simpa)⟩

theorem near (hg : Homogeneous.Branch P g) (hh : Roots g α β) (hG : Solution P G)
    (hΞ : 0 < Ξ) (hp : 0 < P) (hP : P ≤ B)
    (h₀ : p₀ ∈ Voyage.range P B) (hμ : ‖μ‖ ≤ B)
    (ht : A ≤ E) (hR : β⁻¹*exp (-E) ≤ r)
    (hf : Follows hg.toSolution hG hp hΞ A E (min r 1) (closedBall (0:Launch) B))
    (hb : |increment g Ξ A E μ| ≤ b) :
    let p := observer hG hp hΞ A μ p₀ E
    (∃ n : ℤ, |p 0+n • P-Prescription.origin hg.toSolution hp hΞ A μ p₀| ≤ 2*r) ∧
    |p 1| ≤ B+b+1 := by
  let y := observer hg.toSolution hp hΞ A μ p₀
  let v := observer hG hp hΞ A μ p₀
  have hm : 0 < (Reduced.charge Ξ μ).twist := hΞ
  have hy : Voyage.Travels g (Reduced.charge Ξ μ) A y :=
    Voyage.follows hg.toSolution hp hm A p₀
  have hc (i : Fin 2) : |v E i-y E i| < min r 1 :=
    (norm_le_pi_norm (v E-y E) i).trans_lt
      (hf _ (bounded hP h₀ hμ) _ (right_mem_Icc.mpr ht))
  have hu := (hg.destination hh hm hy).2 E ht
  obtain ⟨_,n,hn⟩ := Voyage.represented hp (Voyage.position y)
  have he : y E 1-p₀ 1 = increment g Ξ A E μ := by
    have he := hg.transport (γ := y) hm ht (fun _ hs => hy _ hs.1)
    rw [show y A = p₀ from Reduced.launch ..] at he
    exact he
  refine ⟨⟨n,?_⟩,?_⟩
  · change |v E 0+n • P - Voyage.representative hp (Voyage.position y)| ≤ _
    rw [hn,add_sub_add_right_eq_sub]
    exact (abs_sub_le _ (y E 0) _).trans
      ((add_le_add ((hc 0).le.trans (min_le_left ..)) (hu.trans hR)).trans_eq (two_mul r).symm)
  change |v E 1| ≤ _
  rw [← he] at hb
  rw [abs_le]
  constructor <;> linarith only [abs_lt.mp ((hc 1).trans_le (min_le_right ..)),abs_le.mp h₀.2,
    abs_le.mp hb]

theorem uniform (hΞ : 0 < Ξ) (o : Turn.Orbit) (κ c F B : ℝ) :
    ∃ M, Impulse.Limit o κ c M ∧ ∀ μ, ‖μ‖ ≤ B → Impulse.Fixed (restore F (Reduced.charge Ξ μ)) M := by
  let M := max (max (Impulse.cap o κ c) ((Ξ*exp (F/2))⁻¹))
    (max (B*exp (-F/2)) (B*exp (F/2)))
  refine ⟨M,Impulse.limit (le_trans (le_max_left ..) (le_max_left ..)),fun μ hμ =>
    ⟨pos (show 0 < (Reduced.charge Ξ μ).twist from hΞ) F,
      le_trans (le_max_right ..) (le_max_left ..),?_,?_⟩⟩
  · change |μ 0*exp (-F/2)| ≤ M
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_right ((norm_le_pi_norm μ 0).trans hμ)
      (exp_pos _).le).trans (le_trans (le_max_left ..) (le_max_right ..))
  change |μ 1*exp (F/2)| ≤ M
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_right ((norm_le_pi_norm μ 1).trans hμ)
    (exp_pos _).le).trans (le_trans (le_max_right ..) (le_max_right ..))

end
end Tidal.Insertion
