import Tidal.BandFlux.Inverse
import Tidal.BandFlux.Volume

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


def bounds (N H L : ℝ) : Set Base := Icc ![N,-H,-L] ![2*N,H,L]
def box (N H L : ℝ) (B : Set ℝ) := unpack ⁻¹' (B ×ˢ bounds N H L)
def portion (N H L : ℝ) (B : Set ℝ) := box N H L B ∩ {u | Good u}

theorem mem_box : u ∈ box N H L B ↔
    u 2 ∈ B ∧ u 0 ∈ Icc N (2*N) ∧ |u 1| ≤ H ∧ |u 3| ≤ L := by
  change _ ∈ B ∧ _ ∈ Icc _ _ ↔ _
  simp only [mem_Icc,Pi.le_def,Fin.forall_fin_succ,Fin.forall_fin_zero,abs_le]
  change u 2 ∈ B ∧ (N ≤ u 0 ∧ -H ≤ u 1 ∧ -L ≤ u 3 ∧ True) ∧
    (u 0 ≤ 2*N ∧ u 1 ≤ H ∧ u 3 ≤ L ∧ True) ↔ _
  tauto

theorem measurable_box (hm : MeasurableSet B) : MeasurableSet (box N H L B) :=
  unpack.measurable (hm.prod measurableSet_Icc)

theorem measurable_portion (hm : MeasurableSet B) : MeasurableSet (portion N H L B) :=
  (measurable_box hm).inter (((measurable_pi_apply 1) (measurableSet_singleton _).compl).inter
    ((measurable_pi_apply 2) measurableSet_Ioo))

theorem size (hn : 0 < N) (hh : 0 < H) (_hl : 0 < L) :
    volume (bounds N H L) = ENNReal.ofReal (4*N*H*L) := by
  rw [bounds,Real.volume_Icc_pi]
  simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty,mul_one]
  change ENNReal.ofReal (2*N-N)*(ENNReal.ofReal (H-(-H))*ENNReal.ofReal (L-(-L))) = _
  simp only [sub_neg_eq_add,two_mul,add_sub_cancel_right]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def weight (B : Set ℝ) := ∫⁻ r in B, ENNReal.ofReal r

theorem integrate (hn : 0 < N) (hh : 0 < H) (hl : 0 < L) (hm : MeasurableSet B) :
    (∫⁻ u in box N H L B, ENNReal.ofReal (H*u 2)) =
      ENNReal.ofReal (4*N*H^2*L)*weight B := by
  have hp : MeasurePreserving unpack volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 2
  let f : ℝ × Base → ℝ≥0∞ := fun z => ENNReal.ofReal (H*z.1)
  have hf : Measurable f := (measurable_const.mul measurable_fst).ennreal_ofReal
  have hd := setLIntegral_map (μ := volume) (hm.prod
    (show MeasurableSet (bounds N H L) from measurableSet_Icc)) hf unpack.measurable
  rw [hp.map_eq] at hd
  refine hd.symm.trans ?_
  change (∫⁻ z in B ×ˢ bounds N H L, f z ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ hf.aemeasurable]
  simp only [f,setLIntegral_const,ENNReal.ofReal_mul hh.le,size hn hh hl]
  have hf' : Measurable ENNReal.ofReal := measurable_id.ennreal_ofReal
  rw [lintegral_mul_const _ (show Measurable (fun x => ENNReal.ofReal H * ENNReal.ofReal x)
      from measurable_const.mul hf'),lintegral_const_mul _ hf',mul_right_comm,← ENNReal.ofReal_mul hh.le,
    show H*(4*N*H*L) = 4*N*H^2*L by ring]
  rfl

end
end Tidal.BandFlux
