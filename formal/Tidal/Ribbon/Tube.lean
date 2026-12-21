import Tidal.Ribbon.Strip

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ribbon
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave
open scoped ENNReal
variable {C L a b d δ t s u T r A p : ℝ} {x y z : State} {U : Set State}
  {v w : Screen} {D : Datum} {K : Set Datum} {m : ℕ}
open Areal

def unpair : Screen ≃ᵐ ℝ × Datum := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

theorem unpair_preserves : MeasurePreserving unpair volume volume :=
  volume_preserving_piFinSuccAbove (fun _ => ℝ) 0

def pack (r : ℝ) (K : Set Datum) :=
  split 0 ⁻¹' (Ioo 0 r ×ˢ (unpair ⁻¹' (Ioo 0 r ×ˢ K)))

theorem pack_iff : z ∈ pack r K ↔ z 0 ∈ Ioo 0 r ∧ inside r K (drop z) := by
  have he : erase 0 z = drop z := by ext i; simp [erase,drop]
  have hh : unpair (drop z) = ((drop z) 0,tail (drop z)) := by
    refine Prod.ext rfl ?_
    ext i
    change drop z ((0:Fin 4).succAbove i) = drop z i.succ
    rw [Fin.zero_succAbove]
  simp only [pack,inside,mem_preimage,split_eq,he,mem_prod,hh]

theorem pack_volume (r : ℝ) (K : Set Datum) :
    volume (pack r K) = ENNReal.ofReal r * (ENNReal.ofReal r * volume K) := by
  rw [pack,(split_preserves 0).measure_preimage_equiv]
  change ((volume : Measure ℝ).prod volume) _ = _
  rw [Measure.prod_prod,unpair_preserves.measure_preimage_equiv]
  change _ * ((volume : Measure ℝ).prod volume) _ = _
  rw [Measure.prod_prod,Real.volume_Ioo,sub_zero]

theorem pack_measurable (r : ℝ) (h : MeasurableSet K) : MeasurableSet (pack r K) :=
  (split 0).measurable (measurableSet_Ioo.prod (unpair.measurable (measurableSet_Ioo.prod h)))

theorem no_overlap (h : Bounds a b C) (w : Width a b C r)
    (hT : 0 ≤ T) (hK : ∀ D ∈ K, Fits a C D) : InjOn (Areal.tube (fan T)) (pack r K) := by
  intro x hx y hy he
  obtain ⟨hx,hx',h₁⟩ := pack_iff.mp hx
  obtain ⟨hy,hy',h₂⟩ := pack_iff.mp hy
  have hf := hK _ h₁
  have hg := hK _ h₂
  have hu := beginAt h w hx' hf T
  have hv := beginAt h w hy' hg T
  have heq := le_antisymm (order hu hv h w hT hx hy he) (order hv hu h w hT hy hx he.symm)
  unfold Areal.tube at he
  rw [heq] at he
  have hd : drop x = drop y := fan_inj hf.2.1 hg.2.1 (flow_inj hy.1.le he)
  ext i
  cases i using Fin.cases
  · exact heq
  rename_i j
  exact congrFun hd j

theorem jac (h : Bounds a b C) (w : Width a b C r) (T : ℝ)
    (hv : v 0 ∈ Ioo 0 r) (hf : Fits a C (tail v)) :
    a/(2*C) ≤ |(column (State.field (fan T v)) (dFan v)).det| := by
  have hc := one_pos.trans_le h.heat
  have ha := h.speed
  have hn : 0 < v 2 := hf.2.1
  have he : 2*a ≤ v 1 := hf.1
  rw [fan_det,abs_neg]
  apply le_trans _ (le_abs_self _)
  have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (half (hv.2.le.trans w.small)) 2
  have hh : v 2 ≤ C := (volume_start hf T).2
  refine le_trans (b := (1/2)^2*(2*a)/C) (le_of_eq (by ring)) ?_
  have : 0 < v 1 := by linarith
  exact div_le_div₀ (by positivity) (mul_le_mul hm he (by positivity) (sq_nonneg _)) hn hh

end
end Tidal.Ribbon
