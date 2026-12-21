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

/-- Increasing sets of individual observers fixed independently of all
later requests. The bounds are outer measures on the initial slice. -/
structure Audience (P : ℝ) where
  normal : ℕ → Set ℝ
  launch : ℕ → Plane → Set Plane
  labels : ∀ k, normal k ⊆ Ico 0 P
  positions : ∀ k μ, launch k μ ⊆ Pilot.cell P 0
  nested : Monotone normal
  retained : ∀ μ, Monotone (fun k => launch k μ)
  length : ∀ k, volume (Ico 0 P \ normal k) ≤ ENNReal.ofReal (2 * Prescription.tol k)
  area : ∀ (k : ℕ) μ, ‖μ‖ ≤ (k : ℝ) →
    volume (Voyage.range P k \ launch k μ) ≤ ENNReal.ofReal (2 * Prescription.tol k)
  normals : ∀ᵐ x ∂volume, x ∈ Ico 0 P → ∃ k, x ∈ normal k
  launches : ∀ μ, ∀ᵐ q ∂volume, q ∈ Pilot.cell P 0 → ∃ k, q ∈ launch k μ

open Prescription (tol tol_pos tol_sum)

theorem losses {ι : Type} [MeasureSpace ι] {A : Set ι} {p : ℕ → ι → Prop} (k : ℕ)
    (h : ∀ n ≥ k, volume {x ∈ A | ¬p n x} ≤ ENNReal.ofReal (tol n)) :
    volume {x ∈ A | ¬∀ n ≥ k, p n x} ≤ ENNReal.ofReal (2 * tol k) := by
  let B (i : ℕ) := {x ∈ A | ¬p (k+i) x}
  have hi : {x ∈ A | ¬∀ n ≥ k, p n x} ⊆ ⋃ i, B i := by
    intro x hx
    by_contra hn
    apply hx.2
    intro n hn'
    exact of_not_not fun hu => hn (mem_iUnion.mpr ⟨n-k,hx.1,by rwa [Nat.add_sub_of_le hn']⟩)
  have hb (i) : volume (B i) ≤ ENNReal.ofReal (tol k * tol i) := by
    rw [show tol k * tol i = tol (k+i) by simp only [tol,pow_add]]
    exact h _ (Nat.le_add_right ..)
  refine (measure_mono hi).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hb).trans_eq ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (tol_pos k).le (tol_pos i).le)
    (tol_sum.mul_left _),tsum_mul_left]
  simp only [tol]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  congr 1
  ring

theorem audience (h : Fits s hX hY Z U I F δ M) :
    ∃ a : Audience s.P, ∀ n,
      (∀ x ∈ a.normal n, Standing (change s (hY n)) (Z n) (U n) (I n) (F n) (error δ n) x) ∧
      (∀ μ, ∀ q ∈ a.launch n μ, Moving (change s (hY n)) (Z n) (I n) (F n) (error δ n)
        (label (change s (hX n)) μ q) μ q) := by
  let A (n : ℕ) (x : ℝ) := Standing (change s (hY n)) (Z n) (U n) (I n) (F n) (error δ n) x
  let B (μ : Plane) (n : ℕ) (q : Plane) := Moving (change s (hY n)) (Z n)
    (I n) (F n) (error δ n) (label (change s (hX n)) μ q) μ q
  refine ⟨⟨fun k => {x ∈ Ico 0 s.P | ∀ n ≥ k, A n x},
    fun k μ => {q ∈ Pilot.cell s.P 0 | ∀ n ≥ k, B μ n q},
    fun _ _ hx => hx.1,fun _ _ _ hq => hq.1,
    fun _ _ hi _ hx => ⟨hx.1,fun n hn => hx.2 n (hi.trans hn)⟩,
    fun _ _ _ hi _ hq => ⟨hq.1,fun n hn => hq.2 n (hi.trans hn)⟩,?_,?_,?_,?_⟩,
    fun n => ⟨fun _ hx => hx.2 n le_rfl,fun _ _ hq => hq.2 n le_rfl⟩⟩
  · intro k
    refine (measure_mono ?_).trans (losses (p := A) (A := Ico 0 s.P) k
      fun n _ => (h n).normals.trans (ENNReal.ofReal_le_ofReal (min_le_right ..)))
    exact fun x hx => ⟨hx.1,fun hu => hx.2 ⟨hx.1,hu⟩⟩
  · intro k μ hμ
    refine (measure_mono ?_).trans (losses (p := B μ) (A := Voyage.range s.P k) k ?_)
    · exact fun q hq => ⟨hq.1,fun hu => hq.2 ⟨hq.1.1,hu⟩⟩
    intro n hn
    have he : (k:ℝ) ≤ size s.P M n :=
      le_max_of_le_right (le_max_of_le_right (Nat.cast_le.mpr hn))
    apply le_trans _ (((h n).launches μ (hμ.trans he)).trans
      (ENNReal.ofReal_le_ofReal (min_le_right ..)))
    exact measure_mono fun q hq => ⟨⟨hq.1.1,hq.1.2.trans he⟩,hq.2⟩
  · filter_upwards [h.standing] with x hx hc
    obtain ⟨k,hk⟩ := eventually_atTop.mp (hx hc)
    exact ⟨k,hc,hk⟩
  intro μ
  filter_upwards [h.fixed μ] with q hq hc
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hq hc)
  exact ⟨k,hc,hk⟩

end
end Tidal.Universal
