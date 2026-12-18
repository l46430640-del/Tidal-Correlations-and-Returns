import Tidal.Selection.Visits

open Set Filter Topology Real
namespace Tidal.Selection
noncomputable section
open Turn State Flux MeasureTheory Shadow

open BianchiIX

/-! The two arcs can start in the same partial era, with a genuinely
varying phase. The first full era has phase G x, not x. -/

def selected (C σ : ℝ) (u : Base) :=
  line C σ u ∩ (datum u ⁻¹' (reading ⁻¹' window))

def record (u : Base) (l : ℝ) := gaussMap (z u l)

structure Family (C σ : ℝ) (u : Base) : Prop where
  eligible : Eligible C (u 0)
  sign : σ = 1 ∨ σ = -1
  positive : 0 < volume (selected C σ u)

variable {C σ A : ℝ} {u : Base} {l : ℝ}

theorem measurable_selected (C σ : ℝ) (u : Base) : MeasurableSet (selected C σ u) :=
  (measurable_line ..).inter ((measurable_datum.comp (measurable_const.prodMk measurable_id))
    (cont_r.measurable measurableSet_Ioo))

theorem measurable_record (u : Base) : Measurable (record u) :=
  measurable_gaussMap.comp
    (measurable_angle.comp (measurable_datum.comp (measurable_const.prodMk measurable_id)))

theorem extract (he : 0 < volume (fill 1 0 ⁻¹' event C A)) :
    ∃ (u : Base) (σ : ℝ), A ≤ u 0 ∧ (σ = 1 ∨ σ = -1) ∧ 0 < volume (selected C σ u) := by
  by_contra! h
  have hm : MeasurableSet (event C A) := (measurableSet_le measurable_const
    (measurable_pi_apply _)).inter ((measurable_domain C).inter (cont_r.measurable measurableSet_Ioo))
  have hh : ∀ u : Base, ∀ᵐ l ∂volume, datum u l ∉ event C A := by
    intro u
    by_cases hu : A ≤ u 0
    · have hn (σ : ℝ) (hs : σ = 1 ∨ σ = -1) : ∀ᵐ l ∂volume, l ∉ selected C σ u :=
        ae_iff.mpr (by simpa only [not_not] using! le_zero_iff.mp (h u σ hu hs))
      filter_upwards [hn 1 (Or.inl rfl),hn (-1) (Or.inr rfl)] with l hl hr hb
      rcases choose_side (datum u l) with hs|hs
      · exact hl ⟨⟨hb.2.1,hs⟩,hb.2.2⟩
      exact hr ⟨⟨hb.2.1,hs⟩,hb.2.2⟩
    exact Eventually.of_forall fun _ hg => hu hg.1
  have hq := ae_iff.mp (from_lines (P := fun x => x ∉ event C A) hm.compl hh)
  exact he.ne' (by simpa only [not_not] using! hq)

theorem families :
    ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ A : ℝ, ∃ (u : Base) (σ : ℝ), A ≤ u 0 ∧ Family C σ u := by
  obtain ⟨C,hC,h⟩ := positive_section
  obtain ⟨b,hb⟩ := eventually_atTop.1 (eligible C)
  refine ⟨C,hC,fun A => ?_⟩
  obtain ⟨u,σ,ht,hs,hp⟩ := extract (h (max A b))
  exact ⟨u,σ,(max_le_iff.mp ht).1,hb _ (max_le_iff.mp ht).2,hs,hp⟩

namespace Family

theorem start_interval (h : Family C σ u) (hl : l ∈ selected C σ u) :
    z u l ∈ Ioo (1/4 : ℝ) (1/3) := by
  obtain ⟨a,ha⟩ := launch hl.1.1 rfl
  have hr := h.eligible.regular hl.1.1 ha
  have hf := hr.shadow 0
  rw [ha.angle_eq,ha.T_eq] at hf
  have he : a.r 0 = reading (datum u l) := by rw [← read_chart,ha.zero,ha.chart_zero]
  rw [he] at hf
  have hw : reading (datum u l) ∈ window := hl.2
  have hc := abs_lt.mp (hf.trans_lt h.eligible.tiny)
  change angle (datum u l) ∈ Ioo (1/4 : ℝ) (1/3)
  unfold window at hw
  constructor <;> linarith [hw.1,hw.2]

theorem three (h : Family C σ u) (hl : l ∈ selected C σ u) :
    ⌊1/z u l⌋₊ = 3 ∧ record u l = 1/z u l-3 := by
  obtain ⟨ha,hb⟩ := h.start_interval hl
  have hp : 0 < z u l := by linarith
  have hc : 3 ≤ 1/z u l := (le_div_iff₀ hp).mpr (by linarith)
  have hd : 1/z u l < 4 := (div_lt_iff₀ hp).mpr (by linarith)
  have he : ⌊1/z u l⌋ = 3 := Int.floor_eq_iff.mpr (by norm_num at hc hd ⊢; exact ⟨hc,hd⟩)
  exact ⟨(Nat.floor_eq_iff (by positivity)).mpr (by norm_num at hc hd ⊢; exact ⟨hc,hd⟩),
    by rw [record,gaussMap,Int.fract,he]; norm_num⟩
theorem realization (h : Family C σ u) (hl : l ∈ selected C σ u) :
    Transverse.Realizes (4*C) (u 0) (u 1) (exp (u 2)) σ l (z u l) :=
  realizes hl.1.1 rfl h.eligible.grow h.sign hl.1.2

theorem bilip (h : Family C σ u) {m : ℝ} (hl : l ∈ selected C σ u) (hm : m ∈ selected C σ u) :
    |l-m| ≤ 4*(u 0)^6*|record u l-record u m| ∧
    |record u l-record u m| ≤ 16*(4*(u 0)^3+1)*|l-m| := by
  obtain ⟨ha,hb⟩ := Transverse.bounds h.eligible.strong h.eligible.inverse
    (h.realization hl) (h.realization hm)
  obtain ⟨hl',hu⟩ := h.start_interval hl
  obtain ⟨hm',hv⟩ := h.start_interval hm
  have hp : 0 < z u l := by linarith
  have hq : 0 < z u m := by linarith
  have he : |z u l-z u m| = |record u l-record u m| * (z u l*z u m) := by
    rw [abs_sub_comm (z u l),(h.three hl).2,(h.three hm).2,
      ← abs_of_pos (mul_pos hp hq),← abs_mul]
    congr 1
    field_simp
    ring
  have hx := mul_le_one₀ (by linarith : z u l ≤ 1) hq.le (by linarith : z u m ≤ 1)
  have hy := mul_le_mul hl'.le hm'.le (by norm_num) hp.le
  constructor
  · exact ha.trans (mul_le_mul_of_nonneg_left (he.le.trans
      (mul_le_of_le_one_right (abs_nonneg _) hx)) (by positivity))
  · linarith only [he,hb,mul_le_mul_of_nonneg_left hy (abs_nonneg (record u l-record u m))]

theorem fiber (h : Family C σ u) :
    Fiber (selected C σ u) (record u) (4*(u 0)^6) := by
  refine ⟨measurable_selected ..,(measurable_record u).aemeasurable,?_,by positivity,
    fun _ hl _ hm => (h.bilip hl hm).1⟩
  intro l hl
  have hi := ((h.eligible.fiber h.sign).image l hl.1).2
  exact ⟨gaussMap_mem_unit hi, gaussMap_irrational hi⟩

theorem typical (h : Family C σ u) :
    ∀ᵐ l ∂volume.restrict (selected C σ u), GoodBase (selected C σ u) (record u) l :=
  h.fiber.almost_every_base

theorem exists_base (h : Family C σ u) :
    ∃ l, GoodBase (selected C σ u) (record u) l :=
  h.fiber.exists_base h.positive

end Family

/-- The event numbered zero ends the partial era. Every gap from
there on is a full era length. -/
structure Code (a : Train) (y : ℝ) (eventIndex : ℕ → ℕ) : Prop where
  initial : eventIndex 0 = 2
  before : ∀ i < eventIndex 0, a.r i ≤ 1/2
  right : ∀ k, 1/2 < a.r (eventIndex k)
  inside : ∀ k i, eventIndex k < i → i < eventIndex (k+1) → a.r i ≤ 1/2
  lengths : ∀ k, eventIndex (k+1)-eventIndex k = ⌊1/gaussMap^[k] y⌋₊
  rank : ∀ k, q a.r (eventIndex k) = 1+gaussMap^[k] y
  bits : ∀ k, cutLevel < a.r (eventIndex k) ↔ gaussMap^[k] y < √2-1

theorem read_bit {a : Train} {c : ℝ} (h : a.Late c (3/2))
    (hb : ∀ i, 1 ≤ a.T i*|a.r i-cutLevel|) (i : ℕ) :
    cutLevel < a.r i ↔ q a.r i < √2 := by
  obtain ⟨ht,_,_,_,he⟩ := h.sizes i
  have hp : 0 < a.T i := by linarith
  have hd : |Shadow.phase a.r i-a.r i| < |a.r i-cutLevel| := by
    apply (h.shadow i).trans_lt
    rw [exp_neg,inv_eq_one_div,div_lt_iff₀' (exp_pos _)]
    exact (hb i).trans_lt (mul_lt_mul_of_pos_right
      (lt_trans (by nlinarith : a.T i < 2*a.T i^2) he)
      (pos_of_mul_pos_right (by linarith [hb i]) hp.le))
  unfold q
  rw [div_lt_iff₀ (h.regular.exactPhase i).1,← div_lt_iff₀' (by positivity : (0:ℝ)<√2)]
  change _ ↔ cutLevel < Shadow.phase a.r i
  rcases lt_or_ge cutLevel (a.r i) with hl|hl
  · rw [abs_of_pos (sub_pos.mpr hl)] at hd
    exact iff_of_true hl (by linarith [(abs_lt.mp hd).1])
  rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hd
  exact iff_of_false hl.not_gt (by linarith [(abs_lt.mp hd).2])

theorem Family.code (h : Family C σ u) (hl : l ∈ selected C σ u)
    {a : Train} (ha : Launch a (datum u l)) :
    ∃ j, StrictMono j ∧ Code a (record u l) j := by
  have hs := h.eligible.regular hl.1.1 ha
  let g := hs.regular
  let j := fun k => g.enter 0 k + g.last (g.enter 0 k)
  have hj (k : ℕ) : j k + 1 = g.enter 0 (k+1) := (g.enter_succ 0 k).symm
  have h0 : g.last 0 + 1 = 3 := by
    rw [← g.floor,q,ha.angle_eq]; exact (h.three hl).1
  have he : j 0 = 2 := by
    change 0 + g.last 0 = 2
    omega
  have hq (k : ℕ) : q a.r (j k) = 1+gaussMap^[k] (record u l) := by
    rw [(g.era 0 k).2,ha.angle_eq,Function.iterate_succ_apply]
    rfl
  have hm : StrictMono j := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (hj k).le.trans (Nat.le_add_right ..)
  refine ⟨j,hm,he,?_,fun k => g.is_right _,?_,?_,hq,?_⟩
  · intro i hi
    rw [he] at hi
    simpa using g.is_left 0 (j := i) (by omega)
  · intro k i hi hu
    have hb : g.enter 0 (k+1) ≤ i := (hj k).ge.trans hi
    change i < g.enter 0 (k+1) + g.last (g.enter 0 (k+1)) at hu
    simpa only [Nat.add_sub_of_le hb] using g.is_left (g.enter 0 (k+1))
      (j := i-g.enter 0 (k+1)) (by omega)
  · intro k
    have hd := (g.era 0 (k+1)).1
    rw [← hj,← hj,ha.angle_eq,Function.iterate_succ_apply,Nat.add_sub_add_right] at hd
    exact hd
  · intro k
    rw [read_bit hs.toLate (ha.sizes hl.1.1 h.eligible.grow).2.1,hq]
    constructor <;> intro <;> linarith

end
end Tidal.Selection
