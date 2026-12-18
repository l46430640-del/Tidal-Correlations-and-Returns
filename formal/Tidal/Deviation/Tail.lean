import Tidal.Entropy.Shannon

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

/-! Conditional estimates use Lebesgue probability on (0,1). The
constant is two per coordinate and does not depend on either depth. -/

instance phase_prob : IsProbabilityMeasure phase where
  measure_univ := by simp [phase]

abbrev Pair := ℝ × ℝ
abbrev area := phase.prod phase
abbrev invariant := gaussMeasure.prod gaussMeasure

def Valid (p : Pair) := Point p.1 ∧ Point p.2
def moves (i j : ℕ) : Pair → Pair := Prod.map gaussMap^[i] gaussMap^[j]

theorem measurable_moves (i j : ℕ) : Measurable (moves i j) :=
  (measurable_gaussMap.iterate _).prodMap (measurable_gaussMap.iterate _)

theorem moves_add (i j m n : ℕ) (p : Pair) :
    moves m n (moves i j p) = moves (m+i) (n+j) p := by
  simp [moves,Prod.map,Function.iterate_add_apply]

theorem valid_ae : ∀ᵐ p ∂area, Valid p :=
  (Measure.quasiMeasurePreserving_fst.ae point_ae).and
    (Measure.quasiMeasurePreserving_snd.ae point_ae)

theorem Valid.moves {p : Pair} (hp : Valid p) (i j : ℕ) : Valid (moves i j p) :=
  ⟨hp.1.iter _,hp.2.iter _⟩

theorem area_ac : area ≪ invariant :=
  volume_restrict_absolutelyContinuous_gaussMeasure.prod
    volume_restrict_absolutelyContinuous_gaussMeasure

theorem cancel_word (w : List ℕ) (hw : ∀ i ∈ w, 1 ≤ i) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    gaussMap^[w.length] (gaussWord w x) = x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hw' : ∀ i ∈ w, 1 ≤ i := fun i hi => hw i (by simp [hi])
    rw [List.length_cons,Function.iterate_succ_apply,gaussWord,
      gaussMap_gaussInv_nat (gaussWord_mem_open_unit w hw' hx) (hw a (by simp))]
    exact ih hw'

variable {i j : ℕ} {A : Set ℝ} {B : Set Pair}

theorem on_cylinder (w : GaussWords i) :
    (phase.restrict (gaussCylinder w.val)).map gaussMap^[i] ≤
      (2*phase (gaussCylinder w.val)) • phase := by
  have hc := measurableSet_gaussCylinder w.val
  apply Measure.le_iff.mpr
  intro A ha
  rw [Measure.map_apply (measurable_gaussMap.iterate _) ha,Measure.restrict_apply' hc,
    Measure.smul_apply,smul_eq_mul,phase,Measure.restrict_apply' measurableSet_Ioo,
    Measure.restrict_apply' measurableSet_Ioo,Measure.restrict_apply' measurableSet_Ioo,
    inter_eq_left.mpr (cyl_sub w)]
  obtain ⟨a,he⟩ := exists_digitPrefix w.val w.property.2
  have h := gaussPrefix_small_set_image_le a w.val.length (ha.inter measurableSet_Ioo) inter_subset_right
  rw [he] at h
  refine le_trans (measure_mono ?_) h
  rintro y ⟨⟨hy,⟨x,hx,rfl⟩⟩,_⟩
  refine ⟨x,⟨?_,hx⟩,rfl⟩
  have he := cancel_word w.val w.property.2 hx
  rw [w.property.1] at he
  exact he ▸ (show gaussMap^[i] (gaussWord w.val x) ∈ A from hy)

def box (w : GaussWords i × GaussWords j) :=
  gaussCylinder w.1.val ×ˢ gaussCylinder w.2.val

theorem measurable_box (w : GaussWords i × GaussWords j) : MeasurableSet (box w) :=
  (measurableSet_gaussCylinder _).prod (measurableSet_gaussCylinder _)

theorem on_box (w : GaussWords i × GaussWords j) (hb : MeasurableSet B) :
    area (box w ∩ moves i j ⁻¹' B) ≤ 4*area B*area (box w) := by
  have h := Measure.prod_mono (on_cylinder w.1) (on_cylinder w.2)
  rw [Measure.map_prod_map _ _ (measurable_gaussMap.iterate i) (measurable_gaussMap.iterate j),
    Measure.prod_restrict,Measure.prod_smul_left,Measure.prod_smul_right] at h
  have he := h B
  rw [Measure.map_apply ((measurable_gaussMap.iterate i).prodMap (measurable_gaussMap.iterate j)) hb,
    Measure.restrict_apply' ((measurableSet_gaussCylinder _).prod (measurableSet_gaussCylinder _)), Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul] at he
  rw [inter_comm]
  refine he.trans_eq ?_
  unfold box
  rw [Measure.prod_prod]
  ring

def Agree (i : ℕ) (x y : ℝ) := ∀ k < i, digits x k = digits y k
def Same (i j : ℕ) (p q : Pair) := Agree i p.1 q.1 ∧ Agree j p.2 q.2

variable {p q : Pair} {x y : ℝ} {m n : ℕ}

theorem same_word : Agree i x y ↔ word x i = word y i := by
  rw [word,word,Subtype.ext_iff]
  simp [gaussPrefixWord,digitPrefix,List.map_inj_left,Agree]

theorem Agree.mono (h : Agree i x y) (hm : m ≤ i) : Agree m x y :=
  fun k hk => h k (hk.trans_le hm)

theorem Agree.symm (h : Agree i x y) : Agree i y x := fun k hk => (h k hk).symm

theorem Agree.shift (h : Agree i x y) (hm : m+n ≤ i) :
    Agree n (gaussMap^[m] x) (gaussMap^[m] y) := by
  intro k hk
  have ht := h (k+m) (by omega)
  simpa only [digits,digit,Function.iterate_add_apply] using ht

theorem Same.shift (h : Same i j p q) {a b : ℕ} (hm : m+a ≤ i) (hn : n+b ≤ j) :
    Same a b (moves m n p) (moves m n q) := ⟨h.1.shift hm,h.2.shift hn⟩

theorem Same.mono (h : Same i j p q) (hm : m ≤ i) (hn : n ≤ j) :
    Same m n p q := ⟨h.1.mono hm,h.2.mono hn⟩

theorem Same.symm (h : Same i j p q) : Same i j q p := ⟨h.1.symm,h.2.symm⟩

def words (i j : ℕ) (p : Pair) := (word p.1 i,word p.2 j)

theorem Valid.mem (hp : Valid p) (i j : ℕ) : p ∈ box (words i j p) :=
  ⟨hp.1.mem _,hp.2.mem _⟩

theorem Valid.word (hp : Valid p) {w : GaussWords i × GaussWords j} (h : p ∈ box w) :
    words i j p = w := Prod.ext (hp.1.eq_word h.1) (hp.2.eq_word h.2)

theorem Valid.agree (hp : Valid p) (hq : Valid q)
    {w : GaussWords i × GaussWords j} (h : p ∈ box w) (h' : q ∈ box w) : Same i j p q := by
  have he := (hp.word h).trans (hq.word h').symm
  exact ⟨same_word.mpr (congrArg Prod.fst he),same_word.mpr (congrArg Prod.snd he)⟩

structure Known (i j : ℕ) (A : Set Pair) : Prop where
  meas : MeasurableSet A
  fixed : ∀ p ∈ A, Valid p → ∀ q, Valid q → Same i j p q → q ∈ A

theorem boxes (B : Set Pair) (hb : MeasurableSet B) (i j : ℕ) :
    area B = ∑' w : GaussWords i × GaussWords j, area (B ∩ box w) := by
  have hd : Pairwise (fun u v : GaussWords i × GaussWords j =>
      Disjoint (B ∩ box u) (B ∩ box v)) := by
    rintro u v h
    apply disjoint_left.mpr
    rintro x ⟨_,hu⟩ ⟨_,hv⟩
    apply h
    exact Prod.ext (by_contra fun hn => disjoint_left.mp (gaussWords_disjoint _ hn) hu.1 hv.1)
      (by_contra fun hn => disjoint_left.mp (gaussWords_disjoint _ hn) hu.2 hv.2)
  rw [← measure_iUnion hd (fun w => hb.inter (measurable_box w))]
  apply measure_congr
  filter_upwards [valid_ae] with p hp
  exact propext ⟨fun h => mem_iUnion.mpr ⟨words i j p,h,hp.mem ..⟩,fun h =>
    (mem_iUnion.mp h).choose_spec.1⟩

theorem Known.conditional {U : Set Pair} (h : Known i j U) (hb : MeasurableSet B) :
    area (U ∩ moves i j ⁻¹' B) ≤ 4*area B*area U := by
  rw [boxes _ (h.meas.inter (measurable_moves i j hb)) i j,boxes U h.meas i j,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases he : ∃ p ∈ U ∩ box w, Valid p
  · obtain ⟨p,hp,hv⟩ := he
    have ha : area (U ∩ box w) = area (box w) := by
      apply measure_congr
      filter_upwards [valid_ae] with q hq
      exact propext ⟨fun hi => hi.2,fun hi =>
        ⟨h.fixed _ hp.1 hv _ hq (hv.agree hq hp.2 hi),hi⟩⟩
    rw [ha]
    refine le_trans ?_ (on_box w hb)
    exact measure_mono (fun _ hq => ⟨hq.2,hq.1.2⟩)
  have hz : area ((U ∩ moves i j ⁻¹' B) ∩ box w) = 0 := by
    rw [← nonpos_iff_eq_zero,← measure_empty (μ := area)]
    apply measure_mono_ae
    filter_upwards [valid_ae] with p hp hu
    exact (he ⟨p,⟨hu.1.1,hu.2⟩,hp⟩).elim
  rw [hz]; exact zero_le

end
end Tidal.Deviation
