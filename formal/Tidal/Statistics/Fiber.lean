import Tidal.Statistics.Records
import Mathlib.MeasureTheory.Covering.Besicovitch
open BianchiIX MeasureTheory Set Filter Metric
open scoped ENNReal Topology Interval

namespace Tidal
noncomputable section

/-!
Transferring typical phase pairs to one fixed base expansion and a
right-density-one set of increments. The domain of the phase can be a
measurable subset of a line, with no interval contained in it.
-/

private theorem cylinder_connected (w : List ℕ) (hw : ∀ k ∈ w, 1 ≤ k) :
    IsPreconnected (gaussCylinder w) := by
  obtain ⟨a, ha⟩ := exists_digitPrefix w hw
  have hc : ContinuousOn (gaussWord (digitPrefix a w.length)) (Ioo (0:ℝ) 1) :=
    fun _ hx => (hasDerivAt_gaussWord_prefix a w.length hx.1.le).continuousAt.continuousWithinAt
  rw [ha] at hc
  exact isPreconnected_Ioo.image _ hc

structure Fiber (E : Set ℝ) (z : ℝ → ℝ) (K : ℝ) : Prop where
  domain : MeasurableSet E
  map : AEMeasurable z (volume.restrict E)
  image : ∀ x ∈ E, z x ∈ Ioo (0:ℝ) 1 ∧ Irrational (z x)
  constant : 0 ≤ K
  lower : ∀ x ∈ E, ∀ y ∈ E, |x-y| ≤ K * |z x-z y|

variable {E : Set ℝ} {z : ℝ → ℝ} {K : ℝ}

theorem Fiber.domination (f : Fiber E z K) :
    (volume.restrict E).map z ≤ ENNReal.ofReal K • phase := by
  let : phase.Regular := Measure.Regular.restrict_of_measure_ne_top (by simp)
  let : (ENNReal.ofReal K • phase).Regular := Measure.Regular.smul ENNReal.ofReal_ne_top
  apply measure_le_of_gaussCylinder_bounds
  · have hm : MeasurableSet {x : ℝ | Irrational x} :=
      (countable_range ((↑) : ℚ → ℝ)).measurableSet.compl
    apply (ae_map_iff f.map (measurableSet_Ioo.inter hm)).mpr
    exact ae_restrict_of_forall_mem f.domain f.image
  intro w _ hw
  have hu : gaussCylinder w ⊆ Ioo (0:ℝ) 1 := by
    rintro _ ⟨y,hy,rfl⟩
    exact gaussWord_mem_open_unit w hw hy
  rw [Measure.map_apply_of_aemeasurable f.map (measurableSet_gaussCylinder w),
    Measure.restrict_apply' f.domain, Measure.smul_apply, smul_eq_mul, phase,
    Measure.restrict_apply (measurableSet_gaussCylinder w), inter_eq_left.mpr hu]
  refine (Real.volume_le_diam _).trans (ediam_le ?_)
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
  have hxy := (cylinder_connected w hw).ordConnected.uIcc_subset hy hx
  have hd := measure_mono (μ := volume) hxy
  rw [Real.volume_interval] at hd
  rw [edist_dist, Real.dist_eq]
  refine (ENNReal.ofReal_le_ofReal (f.lower x hx' y hy')).trans ?_
  rw [ENNReal.ofReal_mul f.constant]
  exact mul_le_mul_right hd _

theorem Fiber.pull {Q : ℝ → Prop} (f : Fiber E z K) (hq : ∀ᵐ t ∂phase, Q t) :
    ∀ᵐ x ∂volume.restrict E, Q (z x) := by
  apply ae_of_ae_map f.map
  exact (Measure.absolutelyContinuous_of_le_smul f.domination).ae_le hq

/-- The discarded fraction of positive increments tends to zero. -/
def RightFull (D : Set ℝ) :=
  Tendsto (fun r : ℝ => (volume (Ioo 0 r ∩ Dᶜ)).toReal / r) (𝓝[>] 0) (𝓝 0)

theorem right_fibres (he : MeasurableSet E) {P : ℝ → ℝ → Prop}
    (h : ∀ᵐ x ∂volume.restrict E, ∀ᵐ y ∂volume.restrict E, P x y) :
    ∀ᵐ x ∂volume.restrict E, x ∈ E ∧ ∃ D : Set ℝ, MeasurableSet D ∧ D ⊆ Ioi 0 ∧
      RightFull D ∧ ∀ ε ∈ D, x+ε ∈ E ∧ P x (x+ε) := by
  have hd := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume he.compl
  filter_upwards [h, ae_restrict_mem he, ae_restrict_of_ae hd] with x hx hxe hx0
  have hx' := (ae_restrict_iff' he).mp hx
  obtain ⟨B,hB,hm,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hx')
  let D := Ioi (0:ℝ) ∩ ((fun t => x + t) ⁻¹' (E \ B))
  refine ⟨hxe, D, measurableSet_Ioi.inter ((measurable_const.add measurable_id) (he.diff hm)),
    inter_subset_left, ?_, ?_⟩
  · rw [Set.indicator_of_notMem (show x ∉ Eᶜ from not_not.mpr hxe)] at hx0
    have hv := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hx0
    have hz := hv.const_mul (2:ℝ)
    simp only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_zero, mul_zero] at hz
    apply squeeze_zero' _ _ hz
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_nonneg ENNReal.toReal_nonneg (le_of_lt hr)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    have hsub : Ioo 0 r ∩ Dᶜ ⊆
        (fun t => x+t) ⁻¹' ((Eᶜ ∩ closedBall x r) ∪ B) := by
      rintro t ⟨⟨ht,ht'⟩,hn⟩
      by_cases hb : x+t ∈ B
      · exact Or.inr hb
      refine Or.inl ⟨fun h' => hn ⟨ht, h', hb⟩, ?_⟩
      rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht]
      exact ht'.le
    have hle := measure_mono (μ := volume) hsub
    rw [measure_preimage_add] at hle
    have hsm := hle.trans (measure_union_le _ _)
    rw [hnull, add_zero] at hsm
    have hfin : volume (Eᶜ ∩ closedBall x r) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)
    rw [Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
    have hh := ENNReal.toReal_mono hfin hsm
    field_simp
    linarith
  · rintro ε ⟨_,hy,hnb⟩
    refine ⟨hy, Classical.byContradiction fun hn => hnb (hB ?_)⟩
    exact fun H => hn (H hy)

theorem Fiber.transfer (f : Fiber E z K) {P : ℝ × ℝ → Prop}
    (hp : ∀ᵐ p ∂(phase.prod phase), P p) :
    ∀ᵐ x ∂volume.restrict E, x ∈ E ∧ ∃ D : Set ℝ, MeasurableSet D ∧ D ⊆ Ioi 0 ∧
      RightFull D ∧ ∀ ε ∈ D, x+ε ∈ E ∧ P (z x,z (x+ε)) := by
  refine right_fibres (P := fun x y => P (z x, z y)) f.domain ?_
  have ht := Measure.ae_ae_of_ae_prod hp
  filter_upwards [f.pull ht] with x hx
  exact f.pull hx


def Diagonal (x : ℝ) :=
  ∀ i j, Tendsto (freq (cell i) (cell j) x x) atTop (𝓝 (if i = j then 1/2 else 0))

def Paired (x y : ℝ) :=
  (∀ a b : ℕ, ∀ i j,
    Tendsto (freq (cell i) (cell j) (gaussMap^[a] x) (gaussMap^[b] y)) atTop (𝓝 (1/4))) ∧
  (∀ a b : ℕ, ∀ u v : List Bool,
    Tendsto (freq (block u) (block v) (gaussMap^[a] x) (gaussMap^[b] y)) atTop
      (𝓝 ((gaussMeasure (block u)).toReal * (gaussMeasure (block v)).toReal))) ∧
  (∀ a b : ℕ, ∀ u v : List ℕ,
    Tendsto (freq (gaussCylinder u) (gaussCylinder v) (gaussMap^[a] x) (gaussMap^[b] y))
      atTop (𝓝 ((gaussMeasure (gaussCylinder u)).toReal * (gaussMeasure (gaussCylinder v)).toReal)))

def GoodBase (E : Set ℝ) (z : ℝ → ℝ) (x : ℝ) :=
  x ∈ E ∧ Diagonal (z x) ∧ ∃ D : Set ℝ, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
    ∀ ε ∈ D, x+ε ∈ E ∧ Paired (z x) (z (x+ε))

theorem Fiber.almost_every_base (f : Fiber E z K) :
    ∀ᵐ x ∂volume.restrict E, GoodBase E z x := by
  have hp : ∀ᵐ p ∂(phase.prod phase), Paired p.1 p.2 :=
    product_matrix.and (paired_blocks.and paired_cylinders)
  filter_upwards [f.pull diagonal_matrix, f.transfer hp] with x hx h
  exact ⟨h.1, hx, h.2⟩

theorem Fiber.exists_base (f : Fiber E z K) (he : 0 < volume E) :
    ∃ x, GoodBase E z x := by
  have hne : NeZero (volume.restrict E) := ⟨mt Measure.restrict_eq_zero.mp he.ne'⟩
  exact f.almost_every_base.exists

end
end Tidal
