import Tidal.LongCurve.Shrink
import Tidal.LongCurve.Tonelli

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}
variable {P Q : ℝ → Prop} {S : Set (Datum × ℝ)}

def Plenty (k : ℕ) (P : ℝ → Prop) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝[>] 0,
    volume {ε ∈ Ioo 0 t | ¬P ε} ≤ ENNReal.ofReal (B*t^k)

theorem Plenty.mono (h : Plenty k P) (he : ∀ᶠ ε in 𝓝[>] 0, P ε → Q ε) :
    Plenty k Q := by
  obtain ⟨B,hb,hh⟩ := h
  obtain ⟨r,hr,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨B,hb,?_⟩
  filter_upwards [hh,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t h₀ h₁
  apply le_trans _ h₀
  exact measure_mono fun ε hε =>
    ⟨hε.1,fun hp => hε.2 (ht ⟨hε.1.1,hε.1.2.trans (mem_Iio.mp h₁)⟩ hp)⟩

theorem Plenty.add_ae (h : Plenty k P) (he : ∀ᵐ ε ∂volume, Q ε) :
    Plenty k (fun ε => P ε ∧ Q ε) := by
  obtain ⟨B,hb,hh⟩ := h
  refine ⟨B,hb,hh.mono fun t ht => ?_⟩
  refine le_trans (measure_mono_ae ?_) ht
  filter_upwards [he] with ε hε h'
  exact ⟨h'.1,fun hp => h'.2 ⟨hp,hε⟩⟩

theorem typical_size (hS : MeasurableSet S) (hR : 0 < R) (h : ∀ ε ∈ Ioo 0 R,
    volume {v | (v,ε) ∈ S} ≤ ENNReal.ofReal (B*ε^k)) :
    ∀ᵐ v ∂volume, Plenty k (fun ε => (v,ε) ∉ S) := by
  filter_upwards [finite hS h] with v hv
  refine ⟨_,ENNReal.toReal_nonneg (a := ∫⁻ ε in Ioo 0 R, penalty k S (v,ε)),?_⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  simp only [not_not]
  rw [mul_comm,ENNReal.ofReal_mul (pow_nonneg ht.1.le _),ENNReal.ofReal_toReal hv.ne]
  exact tail_bound hS ht.2.le ht.1 v k

theorem density (h : Plenty k P) (hk : 2 ≤ k) :
    Tendsto (fun t => (volume {ε ∈ Ioo 0 t | ¬P ε}).toReal/t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hb,hh⟩ := h
  have hl : Tendsto (fun t : ℝ => B*t) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using! hi.const_mul B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg ENNReal.toReal_nonneg (mem_Ioi.mp ht).le
  filter_upwards [hh,Ioo_mem_nhdsGT one_pos] with t ht hu
  have he := hu.1
  rw [div_le_iff₀ he]
  apply le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht)
  rw [ENNReal.toReal_ofReal (by positivity),mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le hu.2.le hk) hb

end
end Tidal.LongCurve
