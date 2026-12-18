import Tidal.Fresh.Profile
import Tidal.Streak.Edge

open Set Filter Topology Real
namespace Tidal.Fan
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near Sign side)

open Streak (rate rate_pos)
open Letter

variable {g w k p n : ℕ} {θ δ η ε : ℝ} {u v : ℕ → Bool}

def scale (g : ℕ) := log (Resolution.count g) / rate
def profile (g : ℕ) (θ : ℝ) (w : ℕ) := min 1 (θ*scale g/w)

theorem scale_pos (g : ℕ) : 0 < scale g :=
  div_pos (log_pos (Resolution.count_gt g)) rate_pos

theorem width (hw : 0 < w) : Fresh.width p w = min 1 ((p:ℝ)/w) := by
  have hw' : (0:ℝ) < w := by positivity
  rw [Fresh.width,Nat.cast_min]
  rcases le_total (p:ℝ) (w:ℝ) with h|h
  · rw [min_eq_left h,min_eq_right ((div_le_one hw').mpr h)]
  rw [min_eq_right h,div_self hw'.ne',min_eq_left ((one_le_div hw').mpr h)]

theorem clip (x y : ℝ) : |min 1 x-min 1 y| ≤ |x-y| := by
  simp only [min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x-y),neg_le_abs (x-y)]

theorem floor (g w : ℕ) (hw : 0 < w) (θ : ℝ) (hθ : 0 ≤ θ) :
    |Fresh.width ⌊θ*scale g⌋₊ w - profile g θ w| ≤ 1/w := by
  have hs := scale_pos g
  rw [width hw,profile]
  apply (clip _ _).trans
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<w)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [Nat.floor_le (show 0 ≤ θ*scale g by positivity),
    Nat.lt_floor_add_one (θ*scale g)]

/-- A single parameter controls all window sizes, including those
well below or above the logarithmic scale. -/
theorem ceiling (hd : 0 < δ) (hp : (p:ℝ) ≤ (1+δ)*scale g) :
    ∃ θ ∈ Icc (0:ℝ) 1, ∀ w : ℕ, 0 < w → |Fresh.width p w-profile g θ w| ≤ δ := by
  have hs := scale_pos g
  rcases le_total (p:ℝ) (scale g) with he|he
  · refine ⟨p/scale g,⟨by positivity,(div_le_one hs).mpr he⟩,fun w hw => ?_⟩
    rw [width hw,profile,div_mul_cancel₀ _ hs.ne',sub_self,abs_zero]
    exact hd.le
  refine ⟨1,right_mem_Icc.mpr zero_le_one,fun w hw => ?_⟩
  have h₁ : (0:ℝ) < w := by positivity
  rw [width hw,profile,one_mul]
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_left _ (div_le_div_of_nonneg_right he h₁.le)))]
  rcases le_total (w:ℝ) (scale g) with hl|hl
  · rw [min_eq_left ((one_le_div h₁).mpr (hl.trans he)),min_eq_left ((one_le_div h₁).mpr hl),
      sub_self]
    exact hd.le
  rw [min_eq_right ((div_le_one h₁).mpr hl)]
  apply le_trans (sub_le_sub_right (min_le_right 1 _) _)
  rw [← sub_div,div_le_iff₀ h₁]
  linarith only [hp,mul_le_mul_of_nonneg_left hl hd.le]

theorem upper (hd : 0 < δ) :
    ∀ᶠ g : ℕ in atTop, ∀ n : ℕ, rate*(n-(g:ℝ)) < Streak.edge 2 g+0 →
      ((n-g:ℕ):ℝ) ≤ (1+δ)*scale g := by
  have ht : Tendsto Resolution.count atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  filter_upwards [(tendsto_log_atTop.comp ht).eventually (isLittleO_log_id_atTop.def
    (half_pos hd))] with g hg n hn
  rcases le_total n g with hc|hc
  · rw [Nat.sub_eq_zero_of_le hc,Nat.cast_zero]
    exact mul_nonneg (by positivity) (scale_pos _).le
  have hh := log_pos (Resolution.count_gt g)
  have hl := log_pos (Resolution.log_count g)
  rw [Function.comp_apply,id_eq,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hh,
    abs_of_pos hl] at hg
  rw [Nat.cast_sub hc,scale,← mul_div_assoc,le_div_iff₀ rate_pos]
  unfold Streak.edge at hn
  linarith only [hg,hn]

theorem affordable (g : ℕ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    rate*⌊θ*scale g⌋₊ ≤ Streak.edge 1 g+0 := by
  have ht := (Nat.floor_le (mul_nonneg hθ.1 (scale_pos g).le)).trans
    (mul_le_of_le_one_left (scale_pos g).le hθ.2)
  rw [scale,le_div_iff₀ rate_pos] at ht
  unfold Streak.edge scale
  linarith only [ht,log_pos (Resolution.log_count g)]

end
end Tidal.Fan
