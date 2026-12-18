import Tidal.Ranks.Branches

open Set Filter Topology Real
namespace Tidal.Ranks
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! Joint frequencies for a threshold pattern on each side. The
test is on the readings themselves, before or after deletions. -/

def series (k : ℕ) (x : ℝ) : Fin k → ℝ := fun i => gaussMap^[i.val] x

structure Pattern (k : ℕ) where
  test : (Fin k → ℝ) → Prop
  region : Set ℝ
  meas : MeasurableSet region
  exactOn : ∀ x, Point x → (test (series k x) ↔ x ∈ region)
  localTest : ∀ᵐ x ∂gaussMeasure, ∀ᶠ v in 𝓝 (series k x), test v ↔ test (series k x)

variable {k : ℕ} {p : Pair} {s t : Alignment} {X Y : ℕ → ℝ}

def Pattern.prob (A : Pattern k) := gaussMeasure.real A.region

def occurs (A B : Pattern k) (w : Window k) : ℝ :=
  if A.test (fun i => (w i).1) ∧ B.test (fun i => (w i).2) then 1 else 0

theorem occurs_bound (A B : Pattern k) (w : Window k) : |occurs A B w| ≤ 1 := by
  unfold occurs
  split <;> simp

theorem occurs_eq (A B : Pattern k) (hp : Valid p) :
    occurs A B (ideal k p) = (A.region ×ˢ B.region).indicator 1 p := by
  change (if A.test (series k p.1) ∧ B.test (series k p.2) then (1:ℝ) else 0) = _
  simp only [A.exactOn _ hp.1,B.exactOn _ hp.2,indicator,mem_prod,Pi.one_apply]

theorem occurs_cont (A B : Pattern k)
    (ha : ∀ᶠ v in 𝓝 (series k p.1), A.test v ↔ A.test (series k p.1))
    (hb : ∀ᶠ v in 𝓝 (series k p.2), B.test v ↔ B.test (series k p.2)) :
    ContinuousAt (occurs A B) (ideal k p) := by
  have hx : Continuous (fun w : Window k => fun i => (w i).1) :=
    continuous_pi fun i => (continuous_apply i).fst
  have hy : Continuous (fun w : Window k => fun i => (w i).2) :=
    continuous_pi fun i => (continuous_apply i).snd
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [(hx.tendsto (ideal k p)).eventually ha,(hy.tendsto (ideal k p)).eventually hb]
    with w h1 h2
  change occurs A B w = (if A.test (series k p.1) ∧ B.test (series k p.2) then (1:ℝ) else 0)
  rw [occurs,if_congr (and_congr h1 h2) rfl rfl]

theorem product_prob (A B : Pattern k) :
    (∫ p, occurs A B (ideal k p) ∂invariant) = A.prob * B.prob := by
  calc
    _ = ∫ p, (A.region ×ˢ B.region).indicator 1 p ∂invariant :=
      integral_congr_ae (valid_inv.mono fun _ hp => occurs_eq A B hp)
    _ = _ := by
      rw [integral_indicator_one (A.meas.prod B.meas),measureReal_def,Measure.prod_prod,
        ENNReal.toReal_mul]
      rfl

theorem diagonal_prob (A : Pattern k) :
    (∫ p, occurs A A (ideal k p) ∂diagonal) = A.prob := by
  calc
    _ = ∫ p, (A.region ×ˢ A.region).indicator 1 p ∂diagonal :=
      integral_congr_ae (diagonal_valid.mono fun _ hp => occurs_eq A A hp)
    _ = _ := by
      rw [integral_indicator_one (A.meas.prod A.meas),measureReal_def,diagonal,
        Measure.map_apply mirror_meas (A.meas.prod A.meas),
        show mirror ⁻¹' (A.region ×ˢ A.region) = A.region ×ˢ univ by ext; simp [mirror],
        Measure.prod_prod,measure_univ,mul_one]
      rfl

theorem Resolved.both (hp : Resolved p) (hx : Follows p.1 X) (hy : Follows p.2 Y)
    (hs : Matching s t) (A B : Pattern k) :
    Tendsto (average (occurs A B) X Y s t) atTop (𝓝 (A.prob * B.prob)) := by
  rw [← product_prob]
  apply (hp.along hs).limit hx hy (occurs_bound A B)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae A.localTest,
    Measure.quasiMeasurePreserving_snd.ae B.localTest] with q h1 h2
  exact occurs_cont A B h1 h2

theorem fst_diag : diagonal.map Prod.fst = gaussMeasure := by
  rw [diagonal,Measure.map_map measurable_fst mirror_meas,
    show Prod.fst ∘ mirror = Prod.fst from rfl,invariant,Measure.map_fst_prod,measure_univ,one_smul]

theorem snd_diag : diagonal.map Prod.snd = gaussMeasure := by
  rw [diagonal,Measure.map_map measurable_snd mirror_meas,
    show Prod.snd ∘ mirror = Prod.fst from rfl,invariant,Measure.map_fst_prod,measure_univ,one_smul]

theorem Resolved.same (hp : Resolved p) (hx : Follows p.1 X) (hy : Follows p.1 Y)
    (hs : Matching s s) (A : Pattern k) :
    Tendsto (average (occurs A A) X Y s s) atTop (𝓝 A.prob) := by
  rw [← diagonal_prob]
  apply (hp.diag hs).limit hx hy (occurs_bound A A)
  have h1 := A.localTest
  have h2 := A.localTest
  rw [← fst_diag] at h1
  rw [← snd_diag] at h2
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1,
    ae_of_ae_map measurable_snd.aemeasurable h2] with q hu hv
  exact occurs_cont A A hu hv

theorem comparison {z a : ℝ} (h : z ≠ a) :
    ∀ᶠ y in 𝓝 z, (y < a ↔ z < a) ∧ (a < y ↔ a < z) := by
  rcases h.lt_or_gt with h|h
  · filter_upwards [eventually_lt_nhds h] with y hy
    exact ⟨iff_of_true hy h,iff_of_false hy.not_gt h.not_gt⟩
  filter_upwards [eventually_gt_nhds h] with y hy
  exact ⟨iff_of_false hy.not_gt h.not_gt,iff_of_true hy h⟩

theorem fixed_threshold (a : ℝ) (i : Fin k) :
    ∀ᵐ x ∂gaussMeasure, ∀ᶠ v in 𝓝 (series k x),
      (v i < a ↔ series k x i < a) ∧ (a < v i ↔ a < series k x i) := by
  filter_upwards [(measurePreserving_gaussMap.iterate i.val).quasiMeasurePreserving.ae (off a)]
    with x hx
  exact ((continuous_apply i).tendsto (series k x)).eventually (comparison hx)

def successive : Pattern 2 where
  test v := v 0 < median ∧ v 1 < median
  region := ones
  meas := measurableSet_Iio.inter (measurable_gaussMap measurableSet_Iio)
  exactOn _ _ := Iff.rfl
  localTest := by
    filter_upwards [fixed_threshold median (0 : Fin 2),fixed_threshold median (1 : Fin 2)]
      with x h1 h2
    filter_upwards [h1,h2] with v h h' using and_congr h.1 h'.1

def strong : Pattern 2 where
  test v := v 0 < 1/2 ∧ v 1 ∈ Ioo (1/2:ℝ) 1
  region := marked
  meas := (measurableSet_le measurable_const (mdigit 0)).inter
    (measurable_gaussMap measurableSet_Ioo)
  exactOn x hx := by
    have he := digit_iff hx (by decide : 0 < 2)
    norm_num at he
    exact and_congr he.symm Iff.rfl
  localTest := by
    filter_upwards [fixed_threshold (1/2) (0 : Fin 2),fixed_threshold (1/2) (1 : Fin 2),
      fixed_threshold 1 (1 : Fin 2)] with x h1 h2 h3
    filter_upwards [h1,h2,h3] with v h h' h'' using and_congr h.1 (and_congr h'.2 h''.1)

def above (a : ℝ) : Pattern 1 where
  test v := v 0 < a
  region := Iio a
  meas := measurableSet_Iio
  exactOn _ _ := Iff.rfl
  localTest := (fixed_threshold a (0 : Fin 1)).mono fun _ h => h.mono fun _ hh => hh.1

theorem above_prob {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : (above a).prob = rank a := by
  have he : Iio a =ᵐ[gaussMeasure] Ioo 0 a := ae_gaussMeasure_mem_unit.mono
    fun _ hx => propext ⟨fun h => ⟨hx.1,h⟩,fun h => h.2⟩
  change gaussMeasure.real (Iio a) = _
  rw [measureReal_congr he,interval le_rfl ha.1 ha.2,add_zero,log_one,sub_zero]
  rfl

theorem successive_prob : successive.prob = memory := ones_probability
theorem strong_prob : strong.prob = share := marked_probability

end
end Tidal.Ranks
