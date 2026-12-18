import Tidal.Watch.Past
import BianchiIX.Statistics.GaussDigits

open Set Filter Topology Real
namespace Tidal.Trim
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Watch Crossover
open scoped ENNReal Classical

/-! Conditional tail probabilities of the unbounded digit. The
primitive below works at depth zero as well. -/

def back (x : ℝ) (n : ℕ) := (gaussDenoms (digits x) n).2/Q x n
def chance (x : ℝ) (n k : ℕ) := (1+back x n)/((k:ℝ)+1+back x n)
def hit (n k : ℕ) := {x | k+1 ≤ digit x n}
def event (n k : ℕ) := (hit n k).indicator (fun _ => (1:ℝ))

variable {x y : ℝ} {n k : ℕ}

theorem back_range (x : ℝ) (n : ℕ) : back x n ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (gaussDenoms_bounds ..).2.1 (Q_pos ..).le,
    (div_le_one (Q_pos ..)).mpr (gaussDenoms_bounds ..).2.2⟩

theorem chance_range (x : ℝ) (n k : ℕ) : chance x n k ∈ Icc (1/(k+1:ℝ)) (2/(k+1:ℝ)) := by
  obtain ⟨hl,hr⟩ := back_range x n
  unfold chance
  rw [mem_Icc,div_le_div_iff₀ (by positivity) (by positivity),div_le_div_iff₀
    (by positivity) (by positivity)]
  constructor <;> nlinarith

theorem past_back (n : ℕ) : Past n (fun x => back x n) := by
  intro x y _ _ h
  suffices he : gaussDenoms (digits x) n = gaussDenoms (digits y) n by
    change back x n = back y n
    rw [back,back,Q,Q,he]
  clear * - h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gaussDenoms,gaussDenoms,ih (h.mono (Nat.le_succ _)),h n (Nat.lt_succ_self _)]

theorem past_chance (n k : ℕ) : Past n (fun x => chance x n k) := by
  intro x y hx hy h
  change chance x n k = chance y n k
  rw [chance,chance,show back x n = back y n from past_back n x y hx hy h]

theorem mhit (n k : ℕ) : MeasurableSet (hit n k) :=
  measurableSet_le measurable_const (mdigit n)
theorem mevent (n k : ℕ) : Measurable (event n k) := measurable_const.indicator (mhit ..)
theorem mback (n : ℕ) : Measurable fun x => back x n := (mdenoms n).snd.div (mQ n)
theorem mchance (n k : ℕ) : Measurable fun x => chance x n k :=
  (measurable_const.add (mback _)).div (measurable_const.add (mback _))

theorem hit_iff (hx : Point x) (n k : ℕ) :
    x ∈ hit n k ↔ gaussMap^[n] x ∈ Ioo (0:ℝ) (1/((k:ℝ)+1)) := by
  rw [← hx.code,gaussMap_iterate_code]
  simpa [hit,digit_code,shiftDigits] using
    (gaussCode_mem_tail_iff (shiftDigits (digits x) n) ⟨k+1,by omega⟩).symm

def primitive (q p x : ℝ) := x/(q*(q+p*x))

theorem primitive_deriv {q p : ℝ} (hq : 0 < q) (hp : 0 ≤ p) (hx : 0 ≤ x) :
    HasDerivAt (primitive q p) (1/(q+p*x)^2) x := by
  convert! (hasDerivAt_id x).div ((((hasDerivAt_id x).const_mul p).const_add q).const_mul q)
    (by dsimp; positivity) using 1
  simp only [id_eq]
  field_simp
  ring

theorem segment (x : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (branch x n '' Ioo 0 r) = ENNReal.ofReal
      (primitive (Q x n) (gaussDenoms (digits x) n).2 r) := by
  let p := (gaussDenoms (digits x) n).2
  let q := Q x n
  have hp : 0 ≤ p := (gaussDenoms_bounds ..).2.1
  have hq : 0 < q := Q_pos _ _
  have hd (t) (ht : t ∈ Icc 0 r) := primitive_deriv hq hp ht.1
  have hc : ContinuousOn (primitive q p) (Icc 0 r) :=
    fun t ht => (hd _ ht).continuousAt.continuousWithinAt
  have hm : StrictMonoOn (primitive q p) (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) hc
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    have h0 := (show t ∈ Icc 0 r from interior_subset ht).1
    positivity
  have he : volume (branch x n '' Ioo 0 r) = volume (primitive q p '' Ioo 0 r) := by
    unfold branch
    rw [volume_image_eq_lintegral_abs_deriv measurableSet_Ioo (fun t (ht : t ∈ Ioo 0 r) =>
        (hasDerivAt_gaussWord_prefix _ _ ht.1.le).differentiableAt.hasDerivAt)
        (measurableEmbedding_gaussWord _).injective.injOn,
      volume_image_eq_lintegral_abs_deriv measurableSet_Ioo
        (fun _ ht => primitive_deriv hq hp ht.1.le) (hm.injOn.mono Ioo_subset_Icc_self)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [abs_deriv_gaussWord_prefix _ _ ht.1.le,abs_of_nonneg (by positivity)]
    rfl
  rw [he,hc.image_Ioo_of_strictMonoOn hr hm,volume_Ioo]
  simp [primitive,q,p]

theorem phase_length (x : ℝ) (n : ℕ) : phase (cyl x n) = ENNReal.ofReal (len x n) := by
  rw [phase,Measure.restrict_apply' measurableSet_Ioo,
    inter_eq_left.mpr (show cyl x n ⊆ Ioo 0 1 from cyl_sub (word x n)),length]

theorem probability_hit (x : ℝ) (n k : ℕ) :
    phase (hit n k ∩ cyl x n) = ENNReal.ofReal (chance x n k * len x n) := by
  let r := 1/((k:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  have hu : r ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have hs : Ioo 0 r ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right hu
  have he : (hit n k ∩ cyl x n : Set ℝ) =ᵐ[phase] (branch x n '' Ioo 0 r : Set ℝ) := by
    filter_upwards [point_ae] with y hy
    apply propext
    change (y ∈ hit n k ∧ y ∈ cyl x n) ↔ _
    rw [hit_iff hy]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨gaussMap^[n] y,h1,?_⟩
      have h := hy.prefix n
      rw [hy.eq_word h2] at h
      exact h
    rintro ⟨t,ht,rfl⟩
    have hh := cancel_word (word x n).val (word x n).property.2 (hs ht)
    rw [(word x n).property.1] at hh
    change gaussMap^[n] (branch x n t) = t at hh
    exact ⟨by rw [hh]; exact ht,⟨t,hs ht,rfl⟩⟩
  have hem : MeasurableSet (branch x n '' Ioo 0 r) :=
    (measurableEmbedding_gaussWord _).measurableSet_image' measurableSet_Ioo
  have him : branch x n '' Ioo 0 r ⊆ Ioo 0 1 :=
    (image_mono hs).trans (cyl_sub (word x n))
  rw [measure_congr he,phase,Measure.restrict_apply hem,inter_eq_left.mpr him,segment _ _ hr.le]
  congr 1
  have hq := Q_pos x n
  have hp := (gaussDenoms_bounds (digits x) n).2.1
  change _ = chance x n k * (1/(Q x n*(Q x n+(gaussDenoms (digits x) n).2)))
  unfold chance back primitive r
  field_simp

theorem chance_nonneg (x : ℝ) (n k : ℕ) : 0 ≤ chance x n k :=
  le_trans (by positivity) (chance_range ..).1

theorem event_range (n k : ℕ) (x : ℝ) : event n k x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ hit n k <;> simp [event,h]

theorem past_event (n k : ℕ) : Past (n+1) (event n k) := by
  intro x y hx hy h
  simp only [event,indicator,hit,mem_ofPred_eq,← hx.nat_digit,← hy.nat_digit,h n (Nat.lt_succ_self _)]

theorem int_event {f : ℝ → ℝ} (hf : Integrable f phase) (n k : ℕ) :
    Integrable (fun x => f x * event n k x) phase := by
  refine hf.mul_bdd (mevent n k).aestronglyMeasurable (c := 1) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (event_range _ _ _).1]; exact (event_range ..).2

theorem int_chance {f : ℝ → ℝ} (hf : Integrable f phase) (n k : ℕ) :
    Integrable (fun x => f x * chance x n k) phase := by
  refine hf.mul_bdd (mchance n k).aestronglyMeasurable (c := 2/(k+1:ℝ)) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (chance_nonneg ..)]; exact (chance_range ..).2

theorem conditional_cell {f : ℝ → ℝ} (hf : Past n f) (hx : Point x) (k : ℕ) :
    ∫ y in cyl x n, f y * event n k y ∂phase =
    ∫ y in cyl x n, f y * chance y n k ∂phase := by
  have h : ∀ᵐ y ∂phase.restrict (cyl x n), f y = f x ∧ chance y n k = chance x n k := by
    filter_upwards [ae_restrict_of_ae point_ae,
      ae_restrict_mem (show MeasurableSet (cyl x n) from measurableSet_gaussCylinder _)]
      with y hy hm
    have ha := same_word.mpr (hy.eq_word (w := word x n) hm)
    exact ⟨hf _ _ hy hx ha,past_chance _ _ _ _ hy hx ha⟩
  have hl : (fun y => f y*event n k y) =ᵐ[phase.restrict (cyl x n)] fun y => f x*event n k y :=
    h.mono fun _ hh => congrArg (· * _) hh.1
  have hr : (fun y => f y*chance y n k) =ᵐ[phase.restrict (cyl x n)] fun _ => f x*chance x n k :=
    h.mono fun _ hh => congrArg₂ (· * ·) hh.1 hh.2
  rw [integral_congr_ae hl,integral_congr_ae hr,integral_const_mul]
  have hp := len_pos x n
  have hc := chance_nonneg x n k
  unfold event
  rw [setIntegral_indicator (mhit ..),setIntegral_const,setIntegral_const,
    inter_comm,measureReal_def,measureReal_def,probability_hit,phase_length,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hp.le,smul_eq_mul,smul_eq_mul]
  ring

theorem conditional_hit {f : ℝ → ℝ} (hf : Past n f) (hi : Integrable f phase) (k : ℕ) :
    ∫ x, f x * event n k x ∂phase = ∫ x, f x * chance x n k ∂phase := by
  have he {F : ℝ → ℝ} (hF : Integrable F phase) :
      ∫ x, F x ∂phase = ∑' w : GaussWords n, ∫ x in gaussCylinder w.val, F x ∂phase := by
    rw [← integral_iUnion (fun _ => measurableSet_gaussCylinder _) (gaussWords_disjoint n)
      hF.integrableOn,Measure.restrict_eq_self_of_ae_mem (cylinders n)]
  rw [he (int_event hi _ _),he (int_chance hi _ _)]
  apply tsum_congr
  intro w
  obtain ⟨a,ha⟩ := exists_digitPrefix w.val w.property.2
  have hx : Point (gaussCode a) :=
    ⟨⟨gaussCode_pos _,gaussCode_lt_one _⟩,gaussCode_irrational _⟩
  have hw : cyl (gaussCode a) n = gaussCylinder w.val := by
    rw [cyl,word,digits_code]
    rw [w.property.1] at ha
    exact congrArg _ ha
  rw [← hw]
  exact conditional_cell hf hx k

theorem probability (n k : ℕ) :
    phase.real (hit n k) ≤ 2/(k+1:ℝ) := by
  have he := conditional_hit (n := n) (f := fun _ => 1) (fun _ _ _ _ _ => rfl)
    (integrable_const _) k
  simp only [one_mul] at he
  rw [← integral_indicator_one (mhit n k),show (hit n k).indicator (1 : ℝ → ℝ) = event n k
    from rfl,he]
  have hi := int_chance (f := fun _ => 1) (integrable_const _) n k
  simp only [one_mul] at hi
  simpa using integral_mono hi (integrable_const _) (fun x => (chance_range x n k).2)

end
end Tidal.Trim
