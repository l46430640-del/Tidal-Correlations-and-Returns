import Tidal.Deviation.Labels

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

/-! Convergence with exponentially small exceptional area, uniformly in
the matching. The deletion fraction may depend on the tolerance. -/

structure Trial where
  N : ℕ
  p : Pair
  s : Finset ℕ
  t : Finset ℕ
  left : s ⊆ Finset.range N
  right : t ⊆ Finset.range N
  equi : s.card = t.card

namespace Trial

def holes (u : Trial) : ℝ := u.N-(u.s.card:ℝ)

def reliable : Filter Trial where
  sets := {S | ∃ η > 0, ∃ c > 0, ∀ᶠ N : ℕ in atTop,
    ∃ E, area E ≤ ENNReal.ofReal (exp (-c*N)) ∧
      ∀ u : Trial, u.N = N → u.holes ≤ η*N → u.p ∉ E → u ∈ S}
  univ_sets := ⟨1,one_pos,1,one_pos,.of_forall fun _ =>
    ⟨∅,by simp,fun _ _ _ _ => mem_univ _⟩⟩
  sets_of_superset := by
    rintro S V ⟨η,hη,c,hc,h⟩ hV
    refine ⟨η,hη,c,hc,?_⟩
    filter_upwards [h] with N hn
    obtain ⟨E,he,hs⟩ := hn
    exact ⟨E,he,fun u a b d => hV (hs u a b d)⟩
  inter_sets := by
    rintro S V ⟨η,hη,c,hc,h⟩ ⟨ζ,hζ,d,hd,g⟩
    let r := min c d/2
    have hr : 0 < r := by unfold r; positivity
    refine ⟨min η ζ,by positivity,r,hr,?_⟩
    filter_upwards [h,g,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/r))]
      with N hn gn hN
    obtain ⟨E,he,hs⟩ := hn
    obtain ⟨F,hf,hv⟩ := gn
    refine ⟨E ∪ F,(measure_union_le ..).trans ((add_le_add he hf).trans ?_),?_⟩
    · rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      have ht : 2*r = min c d := by unfold r; ring
      have h₂ : 2 ≤ exp (r*N) := by
        linarith only [(div_le_iff₀ hr).mp hN,add_one_le_exp (r*N)]
      calc
        _ ≤ exp (-(2*r)*N)+exp (-(2*r)*N) := by rw [ht]; gcongr <;> simp
        _ ≤ exp (r*N)*exp (-(2*r)*N) := by
          rw [← two_mul]
          gcongr
        _ = _ := by rw [← exp_add]; congr 1; ring
    intro u hN' hu hp
    exact ⟨hs u hN' (hu.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)))
      (fun hh => hp (Or.inl hh)),hv u hN'
      (hu.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)))
      (fun hh => hp (Or.inr hh))⟩

theorem enough {P : Trial → Prop} {η : ℝ} (hη : 0 < η)
    (h : ∀ᶠ N in atTop, ∀ u : Trial, u.N = N → u.holes ≤ η*N → P u) :
    ∀ᶠ u in reliable, P u := by
  refine ⟨η,hη,1,one_pos,?_⟩
  filter_upwards [h] with N hn using ⟨∅,by simp,fun u he hu _ => hn u he hu⟩

theorem large : Tendsto Trial.N reliable atTop :=
  tendsto_atTop.2 fun n => enough one_pos <|
    (eventually_ge_atTop n).mono fun _ hn _ he _ => he.symm ▸ hn

theorem missing : Tendsto (fun u : Trial => u.holes/u.N) reliable (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => enough (half_pos hε) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn u he hh
  have hc := Finset.card_le_card u.left
  rw [Finset.card_range] at hc
  have hu : 0 ≤ u.holes := sub_nonneg.mpr (by exact_mod_cast hc)
  rw [Real.dist_eq,sub_zero,he,abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr hh).trans_lt (by linarith)

theorem kept_ratio : Tendsto (fun u : Trial => (u.s.card:ℝ)/u.N) reliable (𝓝 1) := by
  have h := missing.const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with u hu
  rw [holes,sub_div,div_self (by positivity : (u.N:ℝ) ≠ 0),sub_sub_cancel]

theorem lost_ratio : Tendsto (fun u : Trial => u.holes/u.s.card) reliable (𝓝 0) := by
  have h := missing.div kept_ratio one_ne_zero
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with u hu
  exact div_div_div_cancel_right₀ (by positivity : (u.N:ℝ) ≠ 0) _ _

theorem many : Tendsto (fun u : Trial => u.s.card) reliable atTop := by
  have h := (tendsto_natCast_atTop_atTop.comp large).atTop_mul_pos one_pos kept_ratio
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine h.congr' ?_
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with u hu
  simp [mul_div_cancel₀ _ (show (u.N:ℝ) ≠ 0 by positivity)]

theorem deviation {F : Pair → ℝ} (h : Test F) :
    Tendsto (fun u : Trial => matched F u.p u.N u.s u.t/u.s.card) reliable (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨η,hη,c,hc,hf⟩ := h.all_matchings (half_pos hε)
  refine ⟨η,hη,c,hc,?_⟩
  filter_upwards [hf] with N hn
  refine ⟨_,hn,?_⟩
  rintro u rfl hu hp
  have ht : |matched F u.p u.N u.s u.t| ≤ ε/2*u.s.card := le_of_not_gt fun hh =>
    hp ⟨u.s,kept.mpr ⟨u.left,hu⟩,u.t,kept.mpr ⟨u.right,by rw [← u.equi]; exact hu⟩,u.equi,hh⟩
  change dist _ _ < ε
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ u.s.card)]
  by_cases he : u.s.card = 0
  · simpa [he] using hε
  exact ((div_le_iff₀ (by positivity : (0:ℝ) < u.s.card)).mpr ht).trans_lt (by linarith)

end Trial

end
end Tidal.Deviation
