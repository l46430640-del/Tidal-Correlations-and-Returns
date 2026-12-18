import Tidal.Deviation.Median

open Set Filter Topology Real
namespace Tidal.Recurrence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped Classical ENNReal

/-! A visit to a narrow diagonal strip. The interior interval keeps the
two unbounded calibration functions in a single compact smooth chart. -/

def band (a : ℝ) := {p : Pair | |p.1-p.2| ≤ a}
def zone (a : ℝ) := {p : Pair | p.1 ∈ Icc (1/4:ℝ) (1/2)} ∩ band a

theorem measured (a : ℝ) : MeasurableSet (band a) :=
  measurableSet_le (continuous_fst.sub continuous_snd).abs.measurable measurable_const

theorem zone_meas (a : ℝ) : MeasurableSet (zone a) :=
  (measurable_fst measurableSet_Icc).inter (measured a)

theorem upper (a : ℝ) : area (band a) ≤ ENNReal.ofReal (2*a) := by
  rw [area,Measure.prod_apply (measured a)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (2*a)) ?_).trans (by simp)
  intro x
  have hs : Prod.mk x ⁻¹' band a ⊆ Icc (x-a) (x+a) := by
    intro y hy
    obtain ⟨hl,hu⟩ := abs_le.mp (show |x-y| ≤ a from hy)
    exact ⟨by linarith,by linarith⟩
  refine (measure_mono hs).trans ((Measure.restrict_le_self _).trans ?_)
  rw [Real.volume_Icc,show x+a-(x-a) = 2*a by ring]

theorem lower {a : ℝ} (ha : a ≤ 1/8) :
    ENNReal.ofReal (a/4) ≤ area (zone a) := by
  let I := Icc (1/4:ℝ) (1/2)
  have hI : phase I = ENNReal.ofReal (1/4) := by
    rw [phase,Measure.restrict_apply' measurableSet_Ioo,inter_eq_left.mpr
      (show I ⊆ Ioo (0:ℝ) 1 from fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1,
        lt_of_le_of_lt h.2 (by norm_num)⟩),show I = Icc (1/4:ℝ) (1/2) from rfl,Real.volume_Icc]
    norm_num
  rw [area,Measure.prod_apply (zone_meas a)]
  calc
    _ = ∫⁻ _ in I, ENNReal.ofReal a ∂phase := by
      rw [setLIntegral_const,hI,← ENNReal.ofReal_mul' (by norm_num)]
      ring_nf
    _ ≤ _ := by
      refine le_trans ?_ (setLIntegral_le_lintegral I _)
      apply setLIntegral_mono' measurableSet_Icc
      intro x hx
      have hu : Icc x (x+a) ⊆ Ioo (0:ℝ) 1 :=
        fun y hy => ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
      have hv : phase (Icc x (x+a)) = ENNReal.ofReal a := by
        rw [phase,Measure.restrict_apply' measurableSet_Ioo,inter_eq_left.mpr hu,Real.volume_Icc]
        simp
      apply hv.ge.trans
      exact measure_mono (fun y hy => ⟨hx,show |x-y| ≤ a from abs_le.mpr
        ⟨by linarith [hy.1,hy.2],by linarith [hy.1,hy.2]⟩⟩)

theorem compare_area (s : Set Pair) : area.real s ≤ 4*invariant.real s ∧
    invariant.real s ≤ 4*area.real s := by
  have hl := Measure.prod_mono equivalent.1 equivalent.1
  have hh := Measure.prod_mono equivalent.2 equivalent.2
  rw [Measure.prod_smul_left,Measure.prod_smul_right] at hl hh
  unfold area invariant Measure.real
  constructor
  · have he := hl s
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul] at he
    have hn := ENNReal.toReal_mono (by finiteness) he
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul] at hn
    norm_num at hn
    linarith
  have he := hh s
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul] at he
  have hn := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul] at hn
  norm_num at hn
  linarith

theorem width {a : ℝ} (ha : 0 ≤ a) : area.real (band a) ≤ 2*a :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (upper a)).trans (ENNReal.toReal_ofReal (by positivity)).le

theorem mass {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/8)) :
    a ≤ 16 * invariant.real (zone a) := by
  have he : a/4 ≤ area.real (zone a) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (lower ha.2)
    rwa [ENNReal.toReal_ofReal (by linarith [ha.1])] at h
  linarith only [he,(compare_area (zone a)).1]

def blur (k : ℕ) : ℝ := 2*(1/4:ℝ)^(k/2)

theorem blur_pos (k : ℕ) : 0 < blur k := by unfold blur; positivity

theorem overlap {a : ℝ} (ha : 0 ≤ a) (k : ℕ) {B : Set Pair} (hb : MeasurableSet B) :
    invariant.real (band a ∩ moves k k ⁻¹' B) ≤
      128*(a+blur k)*invariant.real B := by
  let U := marked (fun p => p ∈ band a) k
  have hw : Known k k U := known_marked ..
  have hu : area U ≤ area (band (a+blur k)) := by
    apply measure_mono_ae
    filter_upwards [valid_ae] with p hp hm
    obtain ⟨q,hq,he,h⟩ := (mem_marked hp).mp hm
    have hf := abs_le.mp (show |q.1-q.2| ≤ a from h)
    have h1 := abs_le.mp (he.1.distance hp.1 hq.1)
    have h2 := abs_le.mp (he.2.distance hp.2 hq.2)
    change |p.1-p.2| ≤ _
    rw [abs_le,blur]
    constructor <;> linarith
  have h1 : area (band a ∩ moves k k ⁻¹' B) ≤ area (U ∩ moves k k ⁻¹' B) := by
    apply measure_mono_ae
    filter_upwards [valid_ae] with p hp hm
    exact ⟨(mem_marked hp).mpr ⟨p,hp,⟨fun _ _ => rfl, fun _ _ => rfl⟩,hm.1⟩,hm.2⟩
  have he := ENNReal.toReal_mono (by finiteness) ((h1.trans (hw.conditional hb)).trans
    (mul_le_mul_right hu _))
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,← measureReal_def] at he
  refine (compare_area _).2.trans ((mul_le_mul_of_nonneg_left he (by norm_num)).trans ?_)
  have hh := blur_pos k
  calc
    _ ≤ 4*(4*(4*invariant.real B)*(2*(a+blur k))) := by
      gcongr
      · exact (compare_area B).1
      · exact width (by positivity)
    _ = _ := by ring

theorem preserve (i : ℕ) : MeasurePreserving (moves i i) invariant invariant :=
  (measurePreserving_gaussMap.iterate i).prod (measurePreserving_gaussMap.iterate i)

end
end Tidal.Recurrence
