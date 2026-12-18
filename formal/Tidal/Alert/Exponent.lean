import Tidal.Alert.Fixed

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)
open Watch (time)
open Crossover (size size_pos size_le log_size_pos same_Q)
open Letter Letter.Sensor

variable {α : Type} {f : Bool × ℕ → α} {d η : ℝ}
variable {ι : Type} {l : Filter ι} {X Y u : ι → ℝ} {t k : ι → ℕ} {S : Set ℝ}

theorem Comparison.one (c : Comparison l S f X Y u t k)
    (A C B : ℝ) (hd : 0 < d) (hη : 0 < η) :
    ∃ H > 0, ∀ J ≥ H, ∀ᶠ i in l,
      let a := ⌈J*log (u i)⌉₊
      split f (X i) (Y i) (t i) ∧ a < t i ∧ Exact f A C d B η (X i) (Y i) (u i) (u i) (t i) a := by
  obtain ⟨K,hK,hp⟩ := c.fixed A C B hd hη
  refine ⟨K+2,by positivity,fun J hJ => ?_⟩
  have hj : 0 < J := by linarith
  let g := fun i => ⌈J*log (u i)⌉₊
  have hg : Tendsto g l atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_log_atTop.comp c.late).const_mul_atTop hj)
  have hh : 1 < h := by linarith only [Watch.Horizon.speed,log_three_gt_d9]
  have hs := c.regular.limit (c.sites.mono fun _ h => h.1) hg
  have hu := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp c.late).const_mul J).add
    (c.late.const_div_atTop 1)
  rw [mul_zero,add_zero] at hu
  filter_upwards [hu.eventually_lt c.extent (one_div_pos.mpr hpos),
    hs.eventually_const_lt hh,hg.eventually (eventually_gt_atTop 0),
    c.late.eventually (eventually_gt_atTop 1),hp] with i h₁ h₂ h₃ h₄ hv
  have hl := log_pos h₄
  have he : J*log (u i) ≤ g i := Nat.le_ceil _
  simp only [Function.comp_apply,id_eq,← mul_div_assoc,← add_div] at h₁
  have h₅ := (div_lt_div_iff_of_pos_right (zero_lt_one.trans h₄)).mp h₁
  have ha : g i < k i := Nat.cast_lt.mp ((Nat.ceil_lt_add_one (mul_pos hj hl).le).trans h₅)
  have h₆ := (one_lt_div (by positivity : 0 < (g i:ℝ))).mp h₂
  have h₇ := mul_le_mul_of_nonneg_right hJ hl.le
  have ho := hv (g i) ha (by linarith only [h₇,he,mul_pos hK hl])
  exact ⟨ho.different,ho.before,ho.high _ (by linarith only [h₆,h₇,he,hl])⟩

theorem Comparison.precision (c : Comparison l S f X Y u t k)
    (A C B : ℝ) (hd : 0 < d) (hη : 0 < η) {g : ι → ℕ} {θ : ℝ} (hθ : 0 < θ) (hl : θ < 1)
    (hg : Tendsto (fun i => (g i:ℝ)/u i) l (𝓝 (θ/h))) (p : ℝ) :
    ∀ᶠ i in l, split f (X i) (Y i) (t i) ∧ g i < t i ∧
      (1 < θ+p → Exact f A C d B η (X i) (Y i) (u i) (p*u i) (t i) (g i)) ∧
      (θ+p < 1 → Common A C d B η (X i) (Y i) (p*u i) (g i)) := by
  have hθ' := div_pos hθ hpos
  have hu := c.late.eventually (eventually_gt_atTop 0)
  have hi : Tendsto g l atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (hg.pos_mul_atTop hθ' c.late).congr' ?_
    filter_upwards [hu] with i he
    exact div_mul_cancel₀ _ he.ne'
  have ht : Tendsto (fun i => time (X i) (g i)/u i) l (𝓝 θ) := by
    have hn := (c.regular.limit (c.sites.mono fun _ h => h.1) hi).mul hg
    rw [mul_div_cancel₀ _ hpos.ne'] at hn
    refine hn.congr' ?_
    filter_upwards [hi.eventually (eventually_gt_atTop 0)] with i he
    exact div_mul_div_cancel₀ (by positivity : (g i:ℝ) ≠ 0)
  obtain ⟨K,hK,hp⟩ := c.fixed A C B hd hη
  have hz := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp c.late
  have h₁ : 1 < θ+p → ∀ᶠ i in l, u i+K*log (u i) ≤ time (X i) (g i)+p*u i := by
    intro h
    filter_upwards [((hz.const_mul K).const_add 1).eventually_lt (ht.add_const p)
      (by simpa using h),hu] with i he hv
    simp only [Function.comp_apply,id_eq] at he
    field_simp at he
    linarith only [he]
  have h₂ : θ+p < 1 → ∀ᶠ i in l, time (X i) (g i)+p*u i ≤ u i-K := by
    intro h
    filter_upwards [((ht.add_const p).add (c.late.const_div_atTop K)).eventually_lt_const
      (by simpa using h : θ+p+0 < 1),hu] with i he hv
    field_simp at he
    linarith only [he]
  filter_upwards [hp,hg.eventually_lt c.extent (div_lt_div_of_pos_right hl hpos),
    (hz.const_mul 2).eventually_lt hg (by simpa using hθ'),hu,
    eventually_all.mpr h₁,eventually_all.mpr h₂] with i hv ha hb hu hh he
  simp only [Function.comp_apply,id_eq,← mul_div_assoc,div_lt_div_iff_of_pos_right hu] at ha hb
  have ho := hv _ (Nat.cast_lt.mp ha) hb.le
  exact ⟨ho.different,ho.before,fun h => ho.high _ (hh h),fun h => ho.low _ (he h)⟩

end
end Tidal.Alert
