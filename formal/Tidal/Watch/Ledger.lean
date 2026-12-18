import Tidal.Watch.Contrast

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x K : ℝ} {Y : ℝ → ℝ} {D : Set ℝ} {f : ℝ → ℕ} {θ : ℝ}

theorem Shared.ledger (ht : Shared x Y D) (hf : Tendsto f (𝓝[D] 0) atTop)
    (hs : Tendsto (fun ε => f ε/horizon ε) (𝓝[D] 0) (𝓝 θ)) (hθ : θ < 1) :
    (∀ᶠ ε in 𝓝[D] 0, f ε ≤ depth x ε) ∧
      Tendsto (fun ε => time x (f ε)/m ε) (𝓝[D] 0) (𝓝 θ) := by
  have hl := nhdsWithin_mono 0 ht.positive
  constructor
  · filter_upwards [hs.eventually_lt (ht.base.asymptotic.mono_left hl) hθ,
      (horizon_top.mono_left hl).eventually (eventually_gt_atTop 0)] with ε h₁ h₂
    change _ < (depth x ε:ℝ)/horizon ε at h₁
    rw [div_lt_div_iff_of_pos_right h₂] at h₁
    exact Nat.cast_le.mp h₁.le
  have h₁ := ((ht.base.typical.lyapunov.comp hf).mul hs).div_const h
  rw [mul_comm h,mul_div_cancel_right₀ _ hpos.ne'] at h₁
  refine h₁.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with ε he
  rw [Function.comp_apply,div_mul_div_cancel₀ (by positivity : (f ε:ℝ) ≠ 0),
    horizon,div_div_eq_mul_div,div_right_comm,mul_div_cancel_right₀ _ hpos.ne',time]

/-- At a fixed fraction of the agreement time the remaining fraction
is the required exponent of precision, off equality. -/
theorem Shared.trade (ht : Shared x Y D) (hf : Tendsto f (𝓝[D] 0) atTop)
    (hs : Tendsto (fun ε => f ε/horizon ε) (𝓝[D] 0) (𝓝 θ)) (hθ' : θ < 1) (p K : ℝ) :
    ∀ᶠ ε in 𝓝[D] 0, (0 < θ → K*log (m ε) ≤ f ε) ∧ f ε ≤ depth x ε ∧
      (1 < θ+p → m ε+K*log (m ε) ≤ time x (f ε)+p*m ε) ∧
      (θ+p < 1 → time x (f ε)+p*m ε ≤ m ε-K*log (m ε)) := by
  have hl := nhdsWithin_mono 0 ht.positive
  have hm := m_top.mono_left hl
  have hn := ht.ledger hf hs hθ'
  have hz := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm).const_mul K
  rw [mul_zero] at hz
  have ha := hs.div_const h
  have hA := ha.congr (f₂ := fun ε => (f ε:ℝ)/m ε) fun ε => by
    rw [horizon,div_div_eq_mul_div,div_right_comm,mul_div_cancel_right₀ _ hpos.ne']
  have hu : 1 < θ+p → ∀ᶠ ε in 𝓝[D] 0, m ε+K*log (m ε) ≤ time x (f ε)+p*m ε := by
    intro h
    have ht := (hz.const_add 1).eventually_lt (hn.2.add_const p) (by simpa using h)
    filter_upwards [ht,hm.eventually (eventually_gt_atTop 0)] with ε he hp
    simp only [Function.comp_apply,id_eq] at he
    field_simp at he
    linarith
  have hv : θ+p < 1 → ∀ᶠ ε in 𝓝[D] 0, time x (f ε)+p*m ε ≤ m ε-K*log (m ε) := by
    intro h
    have ht := ((hn.2.add_const p).add hz).eventually_lt_const (by simpa using h : θ+p+0 < 1)
    filter_upwards [ht,hm.eventually (eventually_gt_atTop 0)] with ε he hp
    simp only [Function.comp_apply,id_eq] at he
    field_simp at he
    linarith
  have hi : 0 < θ → ∀ᶠ ε in 𝓝[D] 0, K*log (m ε) ≤ f ε := by
    intro hθ
    filter_upwards [hz.eventually_lt hA (div_pos hθ hpos),
      hm.eventually (eventually_gt_atTop 0)] with ε hh hp
    simp only [Function.comp_apply,id_eq,← mul_div_assoc,div_lt_div_iff_of_pos_right hp] at hh
    exact hh.le
  filter_upwards [hn.1,eventually_all.mpr hi,eventually_all.mpr hu,eventually_all.mpr hv]
    with ε he hi hu hv
  exact ⟨hi,he,hu,hv⟩

def lead (K ε : ℝ) := ⌈K*log (m ε)⌉₊

theorem Shared.early (ht : Shared x Y D) (hK : 0 < K) :
    Tendsto (lead K) (𝓝[D] 0) atTop ∧
    Tendsto (fun ε => lead K ε/horizon ε) (𝓝[D] 0) (𝓝 0) ∧
    ∀ᶠ ε in 𝓝[D] 0, lead K ε ≤ depth x ε ∧
      ∀ a : ℕ, K*log (m ε) ≤ a → a ≤ time x a := by
  have hl := nhdsWithin_mono 0 ht.positive
  have hm := m_top.mono_left hl
  have hf : Tendsto (lead K) (𝓝[D] 0) atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_log_atTop.comp hm).const_mul_atTop hK)
  have hs : Tendsto (fun ε => lead K ε/horizon ε) (𝓝[D] 0) (𝓝 0) := by
    have hu := (((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm).const_mul K).add
      (hm.const_div_atTop 1)).mul_const h
    rw [mul_zero,add_zero,zero_mul] at hu
    apply squeeze_zero' _ _ hu
    · filter_upwards [(horizon_top.mono_left hl).eventually (eventually_gt_atTop 0)] with ε he
      exact div_nonneg (Nat.cast_nonneg _) he.le
    filter_upwards [hm.eventually (eventually_gt_atTop 1)] with ε he
    simp only [Function.comp_apply,id_eq,← mul_div_assoc,← add_div,horizon,
      div_div_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg hK.le (log_pos he).le)).le hpos.le) (zero_le_one.trans he.le)
  have hh : 1 < h := by linarith only [log_three_gt_d9,Horizon.speed]
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ht.base.typical.lyapunov.eventually_const_lt hh).and
    (eventually_gt_atTop 0))
  refine ⟨hf,hs,?_⟩
  filter_upwards [(ht.ledger hf hs zero_lt_one).1,hf.eventually (eventually_ge_atTop N)]
    with ε he hu
  refine ⟨he,fun a ha => ?_⟩
  obtain ⟨hh,hp⟩ := hN a (hu.trans (Nat.ceil_le.mpr ha))
  exact ((one_lt_div (by positivity : 0 < (a:ℝ))).mp hh).le

end
end Tidal.Watch
