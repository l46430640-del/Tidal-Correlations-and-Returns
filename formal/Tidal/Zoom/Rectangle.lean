import Tidal.Zoom.Partials

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

open Metric

/-! A uniform quantitative estimate for every fixed differential
observable. The bound for a whole box uses only the discrepancy at
its center, with no initial derivative errors. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {x y : ℝ → ℝ → E} {I : Set ℝ} {L : System E} {B M : ℝ}

def band (B : ℝ) := {t : ℝ | |t| ≤ B}
def Bounded (B M : ℝ) (y : ℝ → ℝ → E) := ∀ t ∈ band B, ∀ r ∈ band B, ‖y t r‖ ≤ M

theorem inner {u t : ℝ} (ht : t ∈ band B) (hu : u ∈ uIcc (0:ℝ) t) :
    u ∈ band B := (between hu).1.trans ht

theorem stability (L : System E) (hB : 0 ≤ B) (M : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {I : Set ℝ} {x y : ℝ → ℝ → E},
      band B ⊆ I → Solves L I x → Solves L univ y → Bounded B M y →
      ‖x 0 0-y 0 0‖*C < 1 → ∀ t ∈ band B, ∀ r ∈ band B,
      ‖x t r-y t r‖ ≤ ‖x 0 0-y 0 0‖*C := by
  have hc := isCompact_closedBall (0:E) (M+1)
  obtain ⟨K,hK⟩ := (L.temporal.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  obtain ⟨J,hJ⟩ := (L.spatial.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  have h0 : (0:ℝ) ∈ band B := by simpa [band] using hB
  have he : 1 ≤ exp (K*B) := one_le_exp (by positivity)
  have hf : 1 ≤ exp (J*B) := one_le_exp (by positivity)
  refine ⟨exp (J*B)*exp (K*B),one_le_mul_of_one_le_of_one_le hf he,?_⟩
  intro I x y hI hx hy hb hd t ht r hr
  rw [← mul_assoc] at hd ⊢
  have hj : exp (J* |r|) ≤ exp (J*B) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr J.coe_nonneg)
  have hk : exp (K* |t|) ≤ exp (K*B) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht K.coe_nonneg)
  have hδ : ‖x 0 0-y 0 0‖*exp (J* |r|) < 1 :=
    (mul_le_mul_of_nonneg_left hj (norm_nonneg _)).trans_lt
      ((le_mul_of_one_le_right (by positivity) he).trans_lt hd)
  have ha := compare hJ (fun v _ => hx.space 0 (hI h0) v)
    (fun v _ => hy.space 0 trivial v) (fun v hv => hb 0 h0 v (inner hr hv)) hδ
  have hh : ‖x 0 r-y 0 r‖*exp (K* |t|) ≤ ‖x 0 0-y 0 0‖*exp (J*B)*exp (K*B) :=
    mul_le_mul (ha.trans (mul_le_mul_of_nonneg_left hj (norm_nonneg _))) hk
      (exp_pos _).le (by positivity)
  exact (compare hK (x := fun v => x v r) (y := fun v => y v r)
    (fun v hv => hx.time v (hI (inner ht hv)) r)
    (fun v _ => hy.time v trivial r) (fun v hv => hb v (inner ht hv) r hr) (hh.trans_lt hd)).trans hh

theorem quantitative (L : System E) (hB : 0 ≤ B) (M : ℝ)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p : List Dir) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {I : Set ℝ} {x y : ℝ → ℝ → E},
      band B ⊆ I → Solves L I x → Solves L univ y → Bounded B M y →
      ‖x 0 0-y 0 0‖*C < 1 → ∀ t ∈ band B, ∀ r ∈ band B,
      |partials p (read f x) t r-partials p (read f y) t r| ≤ ‖x 0 0-y 0 0‖*C := by
  obtain ⟨g,hg,he⟩ := expression L hf p
  obtain ⟨D,hD,hd⟩ := stability L hB M
  have hc := isCompact_closedBall (0:E) (M+1)
  have hm : ContDiff ℝ 1 g := hg.of_le (by simp)
  obtain ⟨K,hK⟩ := hm.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  have h₁ : 1 ≤ 1+(K:ℝ) := by simp
  refine ⟨D*(1+K),one_le_mul_of_one_le_of_one_le hD h₁,?_⟩
  intro I x y hI hx hy hb h t ht r hr
  rw [← mul_assoc] at h ⊢
  have hδ := (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (zero_le_one.trans hD)) h₁).trans_lt h
  have hq := hd hI hx hy hb hδ t ht r hr
  rw [he hx t (hI ht),he hy t trivial,← Real.norm_eq_abs]
  have hu := hb t ht r hr
  have hx' : x t r ∈ closedBall 0 (M+1) := by
    rw [mem_closedBall,dist_zero_right]
    linarith only [hu,hq,hδ,norm_sub_norm_le (x t r) (y t r)]
  have hy' : y t r ∈ closedBall 0 (M+1) := by
    rw [mem_closedBall,dist_zero_right]
    linarith only [hu]
  refine (hK.norm_sub_le hx' hy').trans ?_
  rw [mul_comm]
  exact mul_le_mul hq (le_add_of_nonneg_left zero_le_one) K.coe_nonneg
    (mul_nonneg (norm_nonneg _) (zero_le_one.trans hD))

theorem convergence {ι : Type} {l : Filter ι} (L : System E)
    {a b : ι → ℝ → ℝ → E} {J : ι → Set ℝ} (hB : 0 ≤ B)
    (hx : ∀ᶠ i in l, band B ⊆ J i ∧ Solves L (J i) (a i))
    (hy : ∀ᶠ i in l, Solves L univ (b i) ∧ Bounded B M (b i))
    (hi : Tendsto (fun i => a i 0 0-b i 0 0) l (𝓝 0))
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p : List Dir) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ band B, ∀ r ∈ band B,
      |partials p (read f (a i)) t r-partials p (read f (b i)) t r| < ε := by
  obtain ⟨C,_,hC⟩ := quantitative L hB M hf p
  have hh := hi.norm.mul_const C
  rw [norm_zero,zero_mul] at hh
  filter_upwards [hx,hy,hh.eventually (gt_mem_nhds (lt_min one_pos hε))] with i h₁ h₂ h t ht r hr
  exact (hC h₁.1 h₁.2 h₂.1 h₂.2 (lt_min_iff.mp h).1 t ht r hr).trans_lt
    (lt_min_iff.mp h).2

end
end Tidal.Zoom
