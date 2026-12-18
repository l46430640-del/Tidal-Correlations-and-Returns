import Tidal.Echo.Twins
import Tidal.Statistics.Fiber

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped Classical ENNReal

variable {p q : List ℕ}

variable {E : Set ℝ} {f : ℝ → ℝ} {K : ℝ}

def Ahead (E : Set ℝ) (f : ℝ → ℝ) (p q : List ℕ) (x : ℝ) :=
  ∃ y ∈ E, x < y ∧ Twins p q (f x) (f y)

theorem paired_meas (h : MeasurableSet E) (hf : Measurable f) (hi : InjOn f E)
    (p q : List ℕ) (P : List ℕ → Prop) :
    MeasurableSet {x | ∃ y ∈ E, x < y ∧ ∃ w, P w ∧ Legal w ∧
      ∃ z ∈ Ioo (0:ℝ) 1, f x = graft w p z ∧ f y = graft w q z} := by
  let V (a : ℚ) (w : List ℕ) :=
    Ioo (0:ℝ) 1 ∩ graft w q ⁻¹' (f '' (E ∩ Ioi (a:ℝ)))
  have he : {x | ∃ y ∈ E, x < y ∧ ∃ w, P w ∧ Legal w ∧
      ∃ z ∈ Ioo (0:ℝ) 1, f x = graft w p z ∧ f y = graft w q z} =
      ⋃ (a : ℚ) (w : List ℕ) (_ : P w) (_ : Legal w),
        Iio (a:ℝ) ∩ f ⁻¹' (graft w p '' V a w) := by
    ext x
    simp only [mem_iUnion,mem_inter_iff,mem_Iio,mem_preimage,mem_image,mem_ofPred_eq]
    constructor
    · rintro ⟨y,hy,hxy,w,hn,hw,z,hz,hx,he⟩
      obtain ⟨a,ha,hb⟩ := exists_rat_btwn hxy
      exact ⟨a,w,hn,hw,ha,z,⟨hz,y,⟨hy,hb⟩,he⟩,hx.symm⟩
    rintro ⟨a,w,hn,hw,ha,z,⟨hz,y,⟨hy,hb⟩,he⟩,hx⟩
    exact ⟨y,hy,ha.trans hb,w,hn,hw,z,hz,hx.symm,he⟩
  rw [he]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun w =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Iio.inter
      (hf ((Echo.graft_meas ..).measurableSet_image' ?_))
  exact measurableSet_Ioo.inter ((Echo.graft_meas ..).measurable
    ((h.inter measurableSet_Ioi).image_of_measurable_injOn hf (hi.mono inter_subset_left)))

theorem ahead_meas (h : MeasurableSet E) (hf : Measurable f) (hi : InjOn f E)
    (p q : List ℕ) : MeasurableSet {x | Ahead E f p q x} := by
  simpa only [Ahead,Twins,true_and] using paired_meas h hf hi p q (fun _ => True)

theorem many (h : Fiber E f K) (hf : Measurable f) (hp : Legal p) (hq : Legal q)
    (hd : ∀ x y, Twins p q x y → x ≠ y) :
    ∀ᵐ z ∂phase, ∀ x ∈ E, f x = z → Ahead E f p q x ∨ Ahead E f q p x := by
  have hi : InjOn f E := by
    intro x hx y hy he
    have hh := h.lower x hx y hy
    simpa [he,sub_eq_zero] using hh
  let B := E \ ({x | Ahead E f p q x} ∪ {x | Ahead E f q p x})
  have hm : MeasurableSet B := h.domain.diff ((ahead_meas h.domain hf hi p q).union
    (ahead_meas h.domain hf hi q p))
  have ht : volume (f '' B) = 0 := by
    by_contra h'
    have hs : f '' B ⊆ Ioo (0:ℝ) 1 := by
      rintro _ ⟨x,hx,rfl⟩
      exact (h.image _ hx.1).1
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,ht⟩ := twins
      (hm.image_of_measurable_injOn hf (hi.mono sdiff_subset)) hs (pos_of_ne_zero h') hp hq
    rcases lt_or_gt_of_ne (ne_of_apply_ne f (hd _ _ ht)) with hxy|hxy
    · exact hx.2 (.inl ⟨y,hy.1,hxy,ht⟩)
    obtain ⟨w,hw,z,hz,ha,hb⟩ := ht
    exact hy.2 (.inr ⟨x,hx.1,hxy,w,hw,z,hz,hb,ha⟩)
  have hv : ∀ᵐ z ∂phase, z ∉ f '' B :=
    ae_restrict_of_ae (by simpa only [ae_iff,not_not,ofPred_mem_eq] using ht)
  filter_upwards [hv] with z hx x he he'
  by_contra hbad
  exact hx ⟨x,⟨he,hbad⟩,he'⟩

theorem Legal.append {v : List ℕ} (hp : Legal p) (hv : Legal v) : Legal (p++v) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (hp i) (hv i)

def Apart (p q : List ℕ) := ∀ z ∈ Ioo (0:ℝ) 1, gaussWord p z ≠ gaussWord q z

theorem Apart.distinct (hd : Apart p q) (x y : ℝ) (ht : Twins p q x y) : x ≠ y := by
  obtain ⟨w,_,z,hz,rfl,rfl⟩ := ht
  exact (measurableEmbedding_gaussWord w).injective.ne (hd z hz)

theorem Apart.prepend (hd : Apart p q) (w : List ℕ) : Apart (w++p) (w++q) := by
  intro z hz
  rw [gaussWord_append,gaussWord_append]
  exact (measurableEmbedding_gaussWord w).injective.ne (hd z hz)

def Flexible (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∀ p q, Legal p → Legal q → Apart p q → ∀ N : ℕ, ∀ δ > 0, ∃ ε ∈ Ioo 0 δ, x+ε ∈ E ∧
    ∃ w : List ℕ, Legal w ∧ N ≤ w.length ∧ ∃ z ∈ Ioo (0:ℝ) 1,
      (f x = graft w p z ∧ f (x+ε) = graft w q z) ∨
      (f x = graft w q z ∧ f (x+ε) = graft w p z)

theorem flexible_phase (h : Fiber E f K) (hf : Measurable f) :
    ∀ᵐ z ∂phase, ∀ x ∈ E, f x = z → Flexible E f x := by
  have hh : ∀ᵐ z ∂phase, ∀ p q, Legal p → Legal q → Apart p q →
      ∀ x ∈ E, f x = z → Ahead E f p q x ∨ Ahead E f q p x := by
    refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ?_
    refine ae_all_iff.mpr fun hp => ae_all_iff.mpr fun hq => ae_all_iff.mpr fun hd => ?_
    exact many h hf hp hq hd.distinct
  filter_upwards [hh] with t hx x hx' heq
  intro p q hp hq hd N δ hδ
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul K
  rw [mul_zero] at ht
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop N).and (ht.eventually_lt_const hδ)).exists
  let b := List.replicate (2*k) (1:ℕ)
  have hb : Legal b := by
    intro i hi
    have ha := List.mem_replicate.mp hi
    omega
  obtain ⟨y,hy,hxy,hp'⟩ : ∃ y ∈ E, x < y ∧ ∃ w, Legal w ∧ ∃ z ∈ Ioo (0:ℝ) 1,
      (f x = graft w (b++p) z ∧ f y = graft w (b++q) z) ∨
      (f x = graft w (b++q) z ∧ f y = graft w (b++p) z) := by
    rcases hx _ _ (hb.append hp) (hb.append hq) (hd.prepend b) _ hx' heq with
      ⟨y,hy,hxy,w,hw,z,hz,hu⟩ | ⟨y,hy,hxy,w,hw,z,hz,hu⟩
    · exact ⟨y,hy,hxy,w,hw,z,hz,.inl hu⟩
    exact ⟨y,hy,hxy,w,hw,z,hz,.inr hu⟩
  obtain ⟨w,hw,z,hz,hu⟩ := hp'
  have hl : 2*k ≤ (w++b).length := by simp [b]
  have ha (s : List ℕ) : graft w (b++s) z = graft (w++b) s z := by
    simp [graft,gaussWord_append]
  simp only [ha] at hu
  refine ⟨y-x,⟨sub_pos.mpr hxy,?_⟩,by rwa [add_sub_cancel],w++b,hw.append hb,by omega,z,hz,?_⟩
  · rw [← abs_of_pos (sub_pos.mpr hxy),abs_sub_comm]
    refine (h.lower _ hx' _ hy).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_
      h.constant) he)
    have hu' := gaussWord_diameter (w++b) (hw.append hb)
      (Ioo_subset_Icc_self (gaussWord_mem_open_unit p hp hz))
      (Ioo_subset_Icc_self (gaussWord_mem_open_unit q hq hz))
    have hv := hu'.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show k ≤ (w++b).length/2 by omega))
    rcases hu with ⟨a,c⟩|⟨a,c⟩
    · rw [a,c]; exact hv
    rw [a,c,abs_sub_comm]
    exact hv
  rwa [add_sub_cancel]

end
end Tidal.Echo
