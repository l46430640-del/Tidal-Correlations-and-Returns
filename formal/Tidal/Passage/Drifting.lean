import Tidal.Passage.Moving
import Tidal.Passage.Axial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

variable {γ : ℝ → ℝ}

theorem Site.oriented_rate (h : Site a i t) (hγ : HasDerivAt γ v t)
    (hs : 0 < |sin (γ t)|) (hv : |v| ≤ a.o.R t) (hb : 4*small a i ≤ |sin (γ t)|) :
    ∃ d > 0, HasDerivAt (fun u => level a i (γ u) u) d t := by
  have he := (dtilt (a.o.flow _ h.active).hs hγ).const_mul (dir a i)
  rw [mul_add,← mul_assoc,h.sign] at he
  refine ⟨_,?_,he⟩
  have hp := abs_pos.mpr h.nz
  have hz : spin (a.o.s t) (γ t) ≠ 0 := div_ne_zero (abs_pos.mp hs) (cone_pos ..).ne'
  have hh := mul_le_mul_of_nonneg_right hb hp.le
  have ht := drift_rate (a := a) (i := i) (b := 1/2) (v := v) (t := t)
    (θ := γ t) (by linarith only [hv,h.short,hh])
  linarith only [(abs_le.mp ht).1,mul_pos hp (sq_pos_of_ne_zero hz)]

theorem Site.zero (h : Site a i t) {θ : ℝ} :
    axial a.o θ t = 0 ↔ level a i θ t = 0 := by
  have hh : dir a i ≠ 0 := by rcases (orientation a i).1 with hd|hd <;> simp [hd]
  simp [axial,level,div_eq_zero_iff,(gain_pos h.active θ).ne',h.nz,hh]

theorem peak_of_zero (f : Band a i) (ht : t ∈ Ioo (incoming a i) (outgoing a i))
    (ha : sin θ ≠ 0) (hz : level a i θ t = 0) : Peak a i t θ := by
  have h := f.between (Ioo_subset_Icc_self ht)
  have hd : dir a i ≠ 0 := by rcases (orientation a i).1 with h|h <;> simp [h]
  rw [level,(Taub.shifted ha _).2.1,tanh_eq_sinh_div_cosh] at hz
  have hm : Taub.ξ (a.o.s t) θ = 0 := sinh_eq_zero.mp
    ((div_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hd)).resolve_right (cosh_pos _).ne')
  refine ⟨h,ha,?_,hm⟩
  have hl := sweep a i f.left.1.arc h.arc ht.1
  have hr := sweep a i h.arc f.right.1.arc ht.2
  rw [show Taub.offset θ = -a.o.s t from eq_neg_of_add_eq_zero_right hm,abs_neg,
    ← abs_dir a i,abs_lt,← f.edges.1,← f.edges.2]
  exact ⟨hl,hr⟩

theorem Band.encounter (f : Band a i) (hd : 0 < δ) (hb : 4*small a i ≤ δ)
    (hl : lip a i δ < 1) (hs : ∀ t ∈ Icc (incoming a i) (outgoing a i), δ ≤ |sin (γ t)|)
    (hv : Tidal.Data.CausalOn a.o γ (incoming a i) (outgoing a i)) :
    ∃ t, Peak a i t (γ t) ∧ ∀ u ∈ Icc (incoming a i) (outgoing a i),
      axial a.o (γ u) u = 0 ↔ u = t := by
  let x := fun t => level a i (γ t) t
  let I := Icc (incoming a i) (outgoing a i)
  have hg (u : ℝ) (hu : u ∈ I) : ∃ d > 0, HasDerivAt x d u := by
    obtain ⟨v,he,hv⟩ := hv u hu
    exact (f.between hu).oriented_rate he (hd.trans_le (hs _ hu)) hv (hb.trans (hs _ hu))
  have hc : ContinuousOn x I := fun _ h =>
    (hg _ h).choose_spec.2.continuousAt.continuousWithinAt
  have hm : StrictMonoOn x I := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) hc fun u h => ?_
    obtain ⟨_,hp,he⟩ := hg u (interior_subset h)
    exact he.deriv.symm ▸ hp
  have ha : x (incoming a i) < 0 := by
    have hh := f.low hd (hs _ (left_mem_Icc.mpr f.ordered.le))
    unfold x
    linarith only [(abs_le.mp hh).2,hl]
  have he : 0 < x (outgoing a i) := by
    have hh := f.high hd (hs _ (right_mem_Icc.mpr f.ordered.le))
    unfold x
    linarith only [(abs_le.mp hh).1,hl]
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc f.ordered.le hc ⟨ha.le,he.le⟩
  have h : t ∈ Ioo (incoming a i) (outgoing a i) :=
    ⟨(hm.lt_iff_lt (left_mem_Icc.mpr f.ordered.le) ht).mp (ha.trans_eq ht'.symm),
      (hm.lt_iff_lt ht (right_mem_Icc.mpr f.ordered.le)).mp (ht'.trans_lt he)⟩
  refine ⟨t,peak_of_zero f h (abs_pos.mp (hd.trans_le (hs t ht))) ht',fun u hu => ?_⟩
  rw [(f.between hu).zero,← ht']
  exact hm.injOn.eq_iff hu ht

end
end Tidal.Passage
