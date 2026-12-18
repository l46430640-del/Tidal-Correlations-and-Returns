import Tidal.Fluctuation.Words
import Tidal.Deviation.Variation

open Set Filter Topology Real
namespace Tidal.Fluctuation
noncomputable section
open BianchiIX MeasureTheory Deviation Subsequence
open Mixing (I)
open scoped ENNReal Classical

variable {k : ℕ} {F : Alphabet k → ℝ}

/-- A single exponential estimate controls all the indicated
matchings at once; no bound on the number of possible words. -/
theorem simultaneous (hk : 0 < k) (hF : ∀ w, F w ∈ I) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in Trial.reliable,
      |matched (onWord F) u.p u.N u.s u.t-u.s.card*meanWord F| ≤ δ*u.N := by
  obtain ⟨c,hc,h⟩ := fixed_tail hk hd
  let a := c/3
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨η,hη,hcount⟩ := count ha
  refine ⟨η,hη,a,ha,?_⟩
  filter_upwards [h] with n hn
  let R := keep η n ×ˢ keep η n
  let E (v : Finset ℕ × Finset ℕ) :=
    if v.1.card = v.2.card then rare F δ n v.1 v.2 else ∅
  have bound (v) (hv : v ∈ R) : area (E v) ≤ ENNReal.ofReal (exp (-c*n)) := by
    unfold E
    split
    next he =>
      obtain ⟨hs,ht⟩ := Finset.mem_product.mp hv
      exact hn _ (kept.mp hs).1 _ (kept.mp ht).1 he F hF
    simp
  refine ⟨⋃ v ∈ R, E v,?_,?_⟩
  · refine (measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum bound).trans ?_)
    unfold R
    rw [Finset.sum_const,Finset.card_product,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),Nat.cast_mul]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ exp (a*n)*exp (a*n)*exp (-c*n) := by gcongr <;> exact hcount n
      _ = _ := by rw [← exp_add,← exp_add]; unfold a; congr 1; ring
  rintro u rfl hu hp
  have hs := kept.mpr ⟨u.left,hu⟩
  have ht : u.t ∈ keep η u.N := kept.mpr ⟨u.right,by rw [← u.equi]; exact hu⟩
  refine le_of_not_gt fun hh => hp (mem_iUnion.mpr ⟨(u.s,u.t),
    mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hs,ht⟩,?_⟩⟩)
  unfold E
  rw [if_pos u.equi]
  exact hh.le

theorem survivors (hk : 0 < k) (hF : ∀ w, F w ∈ I) :
    Tendsto (fun u => meanOn k (record k) u F) Trial.reliable (𝓝 (meanWord F)) := by
  let W := F ∘ record k
  have hw : Local W k := by
    constructor
    · intro s
      rw [abs_of_nonneg (show 0 ≤ W s from (hF _).1)]
      exact (hF _).2
    intro s t he
    exact congrArg F (funext fun i => by simp only [record,he i i.isLt])
  let M (u : Trial) := matched (onWord F) u.p u.N u.s u.t
  have hn : Tendsto (fun u : Trial => (u.N:ℝ)) Trial.reliable atTop :=
    tendsto_natCast_atTop_atTop.comp Trial.large
  have hb : Tendsto (fun u : Trial => (u.total k W-M u)/u.N) Trial.reliable (𝓝 0) := by
    have ht := (hn.const_div_atTop (k:ℝ)).add (Trial.missing.const_mul (4*(k:ℝ)))
    rw [mul_zero,add_zero] at ht
    refine squeeze_zero_norm (fun u => ?_) ht
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg u.N : (0:ℝ) ≤ u.N),
      ← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (Trial.boundary hw u) (Nat.cast_nonneg _)
  have hm : Tendsto (fun u : Trial => (M u-u.s.card*meanWord F)/u.N)
      Trial.reliable (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun d hd => ?_
    filter_upwards [simultaneous hk hF (half_pos hd),hn.eventually
      (eventually_gt_atTop 0)] with u hu h
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (show 0 < (u.N:ℝ) from h)]
    exact ((div_le_iff₀ h).mpr hu).trans_lt (half_lt_self hd)
  have ha := (hb.add hm).add (Trial.kept_ratio.mul_const (meanWord F))
  have hr := (Trial.starts_ratio k).mul Trial.kept_ratio
  have ht := ha.div hr (by norm_num : (1:ℝ)*1 ≠ 0)
  simp only [zero_add,one_mul,div_one] at ht
  refine ht.congr' ?_
  filter_upwards [Trial.many.eventually (eventually_gt_atTop 0),Trial.large.eventually
    (eventually_gt_atTop 0)] with u hu hl
  change _ = u.total k W / u.starts k
  rw [Pi.div_apply,div_mul_div_cancel₀ (by positivity : (u.s.card:ℝ) ≠ 0),
    ← mul_div_right_comm,← add_div,sub_add_sub_cancel,← add_div,sub_add_cancel,
    div_div_div_cancel_right₀ (by positivity : (u.N:ℝ) ≠ 0)]

theorem word_coordinate (hk : 0 < k) (v : Alphabet k) :
    Tendsto (fun u => observed k (record k) u v) Trial.reliable (𝓝 (mass (record k) v)) := by
  let test (w : Alphabet k) := if v = w then (1:ℝ) else 0
  have ht := survivors hk (F := test) (by intro w; unfold test; split <;> simp [I])
  have hm := (record_label k).meas_eq v
  have he : meanWord test = mass (record k) v := by
    have hf : onWord test = {p | v = readout (record k) p}.indicator (fun _ => (1:ℝ)) := by
      funext p
      simp [test,onWord,indicator]
    rw [meanWord,hf,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [Trial.full k] with u hu
  rw [observed,empiricalMass,Nat.sub_add_cancel hu,inv_mul_eq_div,meanOn]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hv : v = labels u (record k) i <;> simp [test,hv]

end
end Tidal.Fluctuation
