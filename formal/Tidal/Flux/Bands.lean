import Tidal.Flux.Hitting
import Mathlib.Analysis.PSeries

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! Geometric bands and a summable bound for repeated hits. Use
4^b rather than 2^b to keep the two square roots in a band exact. -/

def scale (b : ℕ) : ℝ := 4^b
def width (b : ℕ) : ℝ := (b:ℝ)+1
def root (b : ℕ) := √(width b^3)
def cut (b : ℕ) := 1/(scale b*width b^3)

theorem scale_one (b : ℕ) : 1 ≤ scale b := one_le_pow₀ (by norm_num)
theorem width_one (b : ℕ) : 1 ≤ width b := by unfold width; simp
theorem scale_pos (b : ℕ) : 0 < scale b := zero_lt_one.trans_le (scale_one b)
theorem width_pos (b : ℕ) : 0 < width b := zero_lt_one.trans_le (width_one b)
theorem cut_pos (b : ℕ) : 0 < cut b := by unfold cut scale width; positivity
theorem root_pos (b : ℕ) : 0 < root b := by unfold root width; positivity
theorem root_sq (b : ℕ) : root b^2 = width b^3 := sq_sqrt (by unfold width; positivity)

theorem scale_ge (b : ℕ) : width b ≤ scale b := by
  induction b with
  | zero => norm_num [scale,width]
  | succ b ih =>
    rw [width,Nat.cast_succ,scale,pow_succ]
    unfold width scale at ih
    linarith [show 0 ≤ (b:ℝ) by positivity]

theorem root_le (b : ℕ) : root b ≤ width b^2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [root_sq,← pow_mul]
  exact pow_le_pow_right₀ (width_one _) (by decide)

theorem sum_root : Summable fun b : ℕ => 1/root b := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2))
  refine h.congr fun b => ?_
  rw [root,sqrt_eq_rpow,← rpow_natCast_mul (width_pos _).le]
  norm_num [width]

def reaches (K E : Set State) := {x ∈ K | ∃ t ≥ 0, flow t x ∈ E}

def Rare (E : ℕ → Set State) : Prop :=
  ∃ C : ℝ, ∀ K : Set State, MeasurableSet K → Wandering K →
    ∀ b, volume (reaches K (E b)) ≤ ENNReal.ofReal (C/root b)

variable {E F : ℕ → Set State}

theorem Rare.eventually_on (h : Rare E) {K : Set State} (hk : MeasurableSet K) (hw : Wandering K) :
    ∀ᵐ x ∂volume, x ∈ K → ∀ᶠ b : ℕ in atTop, ∀ t ≥ 0, flow t x ∉ E b := by
  obtain ⟨C,hC⟩ := h
  have hs : Summable fun b => |C|/root b := by
    simpa only [← mul_div_assoc,mul_one] using sum_root.mul_left |C|
  have ht : (∑' b, volume (reaches K (E b))) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b := ENNReal.ofReal (∑' b, |C|/root b))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun b => div_nonneg (abs_nonneg _) (root_pos b).le) hs]
    exact ENNReal.tsum_le_tsum fun b => (hC _ hk hw b).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_abs_self _) (root_pos b).le))
  filter_upwards [ae_eventually_notMem ht] with x hx h
  exact hx.mono fun _ hb t ht he => hb ⟨h,t,ht,he⟩

theorem Rare.eventually (h : Rare E) :
    ∀ᵐ x ∂volume, ∀ᶠ b : ℕ in atTop, ∀ t ≥ 0, flow t x ∉ E b :=
  localize fun _ hk hw => h.eventually_on hk hw

end
end Tidal.Flux
