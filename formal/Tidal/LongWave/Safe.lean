import Tidal.LongWave.Flux

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongWave
noncomputable section
open scoped NNReal

open Real Turn Flux
open scoped ENNReal
variable {C L a b t v u s d h r q T : ℝ} {o : Orbit} {x : State} {K : Set State}
  {i k m : ℕ}

def Balanced (δ : ℝ) (x : State) :=
  ∀ t ≥ 0, exp (-δ*flow t x 0) ≤ State.n (flow t x)

variable {δ : ℝ}

theorem Balanced.later (hh : Balanced δ x) (hs : 0 ≤ s) : Balanced δ (flow s x) := by
  intro t ht
  rw [← flow_add x ht hs]
  exact hh _ (add_nonneg ht hs)

theorem angular (ht : o.a ≤ t) (ha : 1 ≤ o.T o.a)
    (hh : o.h o.a ≤ C) (hc : 1 ≤ C) (hb : o.T t ≤ b) : |o.s t| ≤ 4*C*b^2 := by
  have h₀ := o.T_le le_rfl ht
  have he : o.R o.a ≤ 1 := (o.area_eq le_rfl).symm.trans_le
    (exp_le_one_iff.mpr (by linarith))
  have hs := o.age_le ht
  rw [Orbit.age,Orbit.shift] at hs
  have hl := log_le_sub_one_of_pos (add_pos (o.rpos le_rfl) (mul_pos two_pos (o.hpos le_rfl)))
  have hb' := ha.trans (h₀.trans hb)
  have h₁ : b ≤ b^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg b),
    mul_le_mul_of_nonneg_left (hb'.trans h₁) (by linarith : 0 ≤ C)]

theorem safe (ha : Active x) (hc : 1 ≤ C) (hl : 1 ≤ L)
    (hd : 16 ≤ δ*L) (hx : L*width m ≤ x 0) (hh : State.h x ≤ C)
    (hn : threshold m ≤ State.n x) (he : ∀ t ≥ 0, flow t x ∉ danger C L m) :
    Balanced δ x := by
  obtain ⟨o,h0,h₀⟩ := exists_orbit ha
  have hl' : 0 < L := by linarith
  have hd' : 0 < δ := pos_of_mul_pos_left (by linarith : 0 < δ*L) hl'.le
  have hu : L*width m ≤ o.T 0 := hx.trans_eq (congrFun h₀ 0).symm
  have ht' : 1 ≤ o.T o.a := by rw [h0]; exact (one_le_mul_of_one_le_of_one_le hl (width_one m)).trans hu
  have hh' : o.h o.a ≤ C := by
    rw [h0,← chart_h h0.le,h₀]
    exact hh
  intro t ht
  have hv := h0.le.trans ht
  have hy := hu.trans (o.T_le h0.le ht)
  have hw := (le_mul_of_one_le_right hl'.le (width_one m)).trans hy
  let k := ⌊o.T t/L⌋₊
  have hk : m ≤ k := Nat.le_floor ((le_div_iff₀ hl').mpr
    (by unfold width at hy; linarith))
  have hi : o.T t ≤ L*width k := by
    rw [width,mul_comm]
    exact (div_lt_iff₀ hl').mp (Nat.lt_floor_add_one _) |>.le
  have hj : L*width k ≤ 2*o.T t := by
    have hf := (le_div_iff₀ hl').mp (Nat.floor_le (div_nonneg (hl'.le.trans hw) hl'.le))
    change (k:ℝ)*L ≤ o.T t at hf
    unfold width
    linarith
  rw [path h0 h₀ ht,chart_n hv]
  apply le_trans (b := threshold k)
  · apply exp_le_exp.mpr
    change -δ*o.T t ≤ -8*width k
    linarith only [mul_le_mul_of_nonneg_right hd (width_pos k).le,
      mul_le_mul_of_nonneg_left hj hd'.le]
  by_contra! hb
  have hn' : threshold k ≤ o.n 0 :=
    (exp_le_exp.mpr (by linarith [width_mono hk] : -8*width k ≤ -8*width m)).trans
      (hn.trans_eq (by rw [← h₀,chart_n h0.le]))
  have hc' : ContinuousOn o.n (Icc 0 t) := fun y hy =>
    (o.flow y (h0.le.trans hy.1)).hn.continuousAt.continuousWithinAt
  obtain ⟨u,hu',hu''⟩ := intermediate_value_Icc' ht hc'
    (show threshold k ∈ Icc (o.n t) (o.n 0) from ⟨hb.le,hn'⟩)
  have hr := h0.le.trans hu'.1
  have ht'' := (o.T_le hr hu'.2).trans hi
  apply he u hu'.1
  rw [path h0 h₀ hu'.1]
  apply mem_iUnion.mpr
  refine ⟨k-m,?_⟩
  rw [Nat.add_sub_of_le hk]
  exact ⟨(chart_n hr).trans hu'',⟨zero_le_one.trans (ht'.trans (o.T_le le_rfl hr)),ht''⟩,
    angular hr ht' hh' hc ht'',(chart_h hr).trans_le ((o.h_le le_rfl hr).trans hh')⟩

end
end Tidal.LongWave
