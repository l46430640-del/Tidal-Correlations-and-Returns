import Tidal.Prescription.Protected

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

abbrev observer (h : Solution P g) (hp : 0 < P) (hΞ : 0 < Ξ) (A : ℝ)
    (μ p : Plane) := rider h hp hΞ A (μ,p)
abbrev path (h : Solution P g) (hp : 0 < P) (hΞ : 0 < Ξ) (A : ℝ)
    (μ p : Plane) (t : ℝ) := observer h hp hΞ A μ p t 0
abbrev origin (h : Solution P g) (hp : 0 < P) (hΞ : 0 < Ξ) (A : ℝ)
    (μ p : Plane) := Voyage.label h hp (show 0 < (charge Ξ μ).twist from hΞ) A p

def escape (hg : Solution P g) (hG : Solution P G) (hp : 0 < P) (hΞ : 0 < Ξ)
    (A B ε : ℝ) (f : ℝ → ℝ) (μ : Plane) :=
  {p ∈ Voyage.range P B | ¬Received g G (path hG hp hΞ A μ p)
    (f (origin hg hp hΞ A μ p)) ε}

theorem bounded (hP : P ≤ B) (hp : p ∈ Voyage.range P B) (hμ : ‖μ‖ ≤ B) :
    (μ,p) ∈ closedBall (0:Launch) B := by
  have hx := Voyage.in_cell hp.1
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  refine ⟨hμ,(pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hμ)).mpr ?_⟩
  intro i
  fin_cases i
  · exact (abs_of_nonneg hx.1).trans_le (hx.2.le.trans hP)
  exact hp.2

theorem nearby (hg : Radial o κ c θ P g) (hG : Solution P G) (hr : Horizon.Remaining R (rays g))
    (hΞ : 0 < Ξ) (hP : P ≤ B) (hp : p ∈ Voyage.range P B) (hμ : ‖μ‖ ≤ B)
    (hs : o.a ≤ s) (hR : R (clock o κ s) ≤ r)
    (hf : Follows hg.toSolution hG (period_pos hg.freq) hΞ (clock o κ o.a)
      (clock o κ s) (min r 1) (closedBall (0:Launch) B))
    (hl : Impulse.Limit o κ c M) (hm : Impulse.Fixed (charge Ξ μ) M) :
    let H := period_pos hg.freq
    let α := observer hG H hΞ (clock o κ o.a) μ p (clock o κ s)
    (∃ n : ℤ, |α 0+n • P-origin hg.toSolution H hΞ (clock o κ o.a) μ p| ≤ 2*r) ∧
    |α 1| ≤ Impulse.box M B+1 := by
  let H := period_pos hg.freq
  let q := observer hg.toSolution H hΞ (clock o κ o.a) μ p
  let v := observer hG H hΞ (clock o κ o.a) μ p
  have ht := time_mono le_rfl hs κ
  have hb (i : Fin 2) : |v (clock o κ s) i-q (clock o κ s) i| < min r 1 :=
    (norm_le_pi_norm (v (clock o κ s)-q (clock o κ s)) i).trans_lt
      (hf _ (bounded hP hp hμ) _ (right_mem_Icc.mpr ht))
  obtain ⟨n,hn⟩ := Voyage.shift_to hg hm.twist hr ht p
  change |q (clock o κ s) 0+n • P-origin hg.toSolution H hΞ (clock o κ o.a) μ p| ≤ R (clock o κ s) at hn
  have he : |q (clock o κ s) 1| ≤ Impulse.box M B :=
    Voyage.budget hg hl hm (Voyage.follows hg.toSolution H hm.twist _ p)
      (by simpa [q,observer,rider] using hp.2) hs
  refine ⟨⟨n,?_⟩,?_⟩
  · apply (abs_sub_le _ (q (clock o κ s) 0+n • P) _).trans
    rw [add_sub_add_right_eq_sub]
    exact (add_le_add ((hb 0).le.trans (min_le_left ..)) (hn.trans hR)).trans_eq
      (two_mul r).symm
  · exact (abs_le.mpr (by
      change -_ ≤ v (clock o κ s) 1 ∧ v (clock o κ s) 1 ≤ _
      constructor <;> linarith only [abs_le.mp he,
        abs_lt.mp ((hb 1).trans_le (min_le_right ..))]))

def factor (M B : ℝ) := 2*Impulse.box M B+2*Impulse.box M (Impulse.box M B+1)

variable (H : Batch o κ c θ P s r δ R a b Z g G W T D)
include H

theorem flight_budget (h : Design P r ε U K f a b Z) (hd : N*δ ≤ ε)
    (he : volume (Ico 0 P \ K) ≤ ENNReal.ofReal ε)
    (hΞ : 0 < Ξ) (hP : P ≤ B) (hμ : ‖μ‖ ≤ B)
    (hf : Follows H.radial.toSolution H.joined.result H.joined.room.period hΞ
      (clock o κ o.a) (clock o κ s) (min r 1) (closedBall (0:Launch) B))
    (hl : Impulse.Limit o κ c M) (hm : Impulse.Fixed (charge Ξ μ) M) :
    volume (escape H.joined.base H.joined.result H.joined.room.period hΞ
      (clock o κ o.a) B ε f μ) ≤ ENNReal.ofReal ε * ENNReal.ofReal (factor M B) := by
  let hp := H.joined.room.period
  let γ := observer H.joined.result hp hΞ (clock o κ o.a) μ
  let η := origin H.joined.base hp hΞ (clock o κ o.a) μ
  let v (p) := γ p (clock o κ s)
  let L := Voyage.range P B
  let V := {p ∈ L | η p ∈ Ico 0 P \ K}
  have ha := time_mono le_rfl H.time κ
  have hv : Lift P v := (model H.joined.result hp hm.twist).lift ha
  have hh (p) (hx : p ∈ L) := nearby H.radial H.joined.result H.left hΞ hP hx hμ
    H.time H.short hf hl hm
  have h₀ : volume V ≤ ENNReal.ofReal ε * ENNReal.ofReal (2*Impulse.box M B) :=
    (Voyage.density H.radial hl hm H.left B _).trans (mul_le_mul_of_nonneg_right he bot_le)
  have h₁ := (H.lost hl hm hv (L := L) (fun p hx => (hh p hx).2)).trans
    (mul_le_mul_of_nonneg_right (length_bound H hd) bot_le)
  have h₂ : escape H.joined.base H.joined.result hp hΞ (clock o κ o.a) B ε f μ ⊆
      V ∪ H.misses hm.twist v L := by
    rintro p ⟨hx,hn⟩
    by_cases hk : η p ∈ K
    · obtain ⟨n,hv'⟩ := (hh p hx).1
      refine Or.inr (of_not_not fun hh' => hn (protected_passenger H h hk hm.twist
        (β := γ p) ?_ rfl hv' hx.1 hx hh'))
      exact fun _ ht => Voyage.follows H.joined.result hp hm.twist _ p _ (ha.trans ht)
    exact Or.inl ⟨hx,(Voyage.represented hp _).1,hk⟩
  apply (measure_mono h₂).trans
  rw [factor,ENNReal.ofReal_add (by unfold Impulse.box; positivity)
    (by unfold Impulse.box; positivity),mul_add]
  exact (measure_union_le ..).trans (add_le_add h₀ h₁)

end
end Tidal.Prescription
