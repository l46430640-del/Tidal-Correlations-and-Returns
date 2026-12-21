import Tidal.Paths.Average

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

def lag (A K δ t : ℝ) := δ*exp (K*(t-A))
def start (A K δ t : ℝ) := t - lag A K δ t + δ
def factor (A K δ t : ℝ) := 1 - K*lag A K δ t

structure Short (A B K δ : ℝ) : Prop where
  pos : 0 < K
  span : 1 ≤ K*(B-A)
  width : 0 < δ
  small : K*lag A K δ B < 1

theorem short (hp : 0 < K) (hs : 1 ≤ K*(B-A)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Short A B K δ := by
  have he : Tendsto (fun δ => K*lag A K δ B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [lag,id_eq,zero_mul,mul_zero] using
      ((continuousAt_id (x := (0:ℝ))).tendsto.mul_const (exp (K*(B-A))) |>.const_mul K
        |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin,he.eventually (gt_mem_nhds zero_lt_one)]
    with δ hd hh using ⟨hp,hs,hd,hh⟩

theorem delay (A K δ t : ℝ) : HasDerivAt (start A K δ) (factor A K δ t) t := by
  have hv := ((((hasDerivAt_id' t).sub_const A).const_mul K).exp.const_mul δ)
  apply (((hasDerivAt_id' t).sub hv).add_const δ).congr_deriv
  unfold factor lag
  ring

theorem Short.factor_pos (h : Short A B K δ) (ht : t ≤ B) : 0 < factor A K δ t := by
  apply sub_pos.mpr
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) h.pos.le)) h.width.le) h.pos.le) h.small

theorem Short.window (h : Short A B K δ) (ht : t ∈ Icc A B) :
    A ≤ start A K δ t ∧ start A K δ t + δ ≤ B := by
  have hm : StrictMonoOn (start A K δ) (Icc A B) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t _ => (delay A K δ t).continuousAt.continuousWithinAt
    intro t ht
    rw [(delay A K δ t).deriv]
    exact h.factor_pos (interior_subset ht).2
  have hab := ht.1.trans ht.2
  have h₁ := hm.monotoneOn (left_mem_Icc.mpr hab) ht ht.1
  have h₂ := hm.monotoneOn ht (right_mem_Icc.mpr hab) ht.2
  refine ⟨?_,(add_le_add_left h₂ _).trans ?_⟩
  · simpa [start,lag] using h₁
  unfold start lag
  linarith only [mul_le_mul_of_nonneg_left
    (show 2 ≤ exp (K*(B-A)) by linarith only [h.span,add_one_le_exp (K*(B-A))]) h.width.le]

theorem Short.near (h : Short A B K δ) (ht : t ∈ Icc A B)
    (hi : i ∈ Icc (start A K δ t) (start A K δ t+δ)) :
    dist i t ≤ lag A K δ t := by
  have he : δ ≤ lag A K δ t := le_mul_of_one_le_right h.width.le
    (one_le_exp_iff.mpr (mul_nonneg h.pos.le (sub_nonneg.mpr ht.1)))
  rw [Real.dist_eq,abs_le]
  unfold start at hi
  constructor <;> linarith only [hi.1,hi.2,he,h.width]

end
end Tidal.Paths
