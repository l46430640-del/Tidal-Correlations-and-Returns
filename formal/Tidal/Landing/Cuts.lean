import Tidal.Landing.Leg
import Tidal.Flux.Envelope

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse
variable {o : Orbit} {a : Train} {i : ℕ} {t u x y C r κ σ : ℝ}

def clock (o : Orbit) (κ t : ℝ) := o.T t + κ
def distance (a : Train) (κ : ℝ) (i : ℕ) (t : ℝ) :=
  clock a.o κ t / 2 - dir a i * a.o.s t
def twist (o : Orbit) (t : ℝ) := log (o.φ t)/2 - log (o.n t)

structure Cuts (a : Train) (κ : ℝ) (i : ℕ) (x y : ℝ) : Prop where
  first : OnLeg a κ i x
  last : OnLeg a κ i y
  order : x ≤ y
  half : dir a i * a.o.s x = clock a.o κ x / 2
  quarter : dir a i * a.o.s y = clock a.o κ y / 4

theorem cross (h : t ∈ Pulse.leg a i) (hp : 0 ≤ clock a.o κ (a.z (i+1)))
    (hc : 0 < r) (ht : clock a.o κ t / r ≤ |a.o.s t|) :
    ∃ u ∈ Icc t (a.z (i+1)), |a.o.s u| = clock a.o κ u / r := by
  have ha := (a.starts i).trans h.1
  have hl : ContinuousOn (fun z => clock a.o κ z) (Icc t (a.z (i+1))) :=
    fun z hz => ((a.o.dT (ha.trans hz.1)).continuousAt.add
      (continuousAt_const (y := κ))).continuousWithinAt
  have hs := ((a.o.s_cont ha (a.z (i+1))).abs.sub (hl.div_const r))
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' h.2 hs
    (show (0:ℝ) ∈ Icc _ _ from ⟨sub_nonpos.mpr (by
      dsimp only
      rw [(a.chain i).right,abs_zero]; exact div_nonneg hp hc.le),sub_nonneg.mpr ht⟩)
  exact ⟨_,hu,sub_eq_zero.mp he⟩

theorem cuts (ht : 0 ≤ a.T i+κ) (hw : width a κ i < a.v (i+1)) :
    ∃ x y, Cuts a κ i x y := by
  have hc : crest a i ∈ Pulse.leg a i := Ioo_subset_Icc_self (top a i).1
  have hh : clock a.o κ (crest a i) / 2 ≤ |a.o.s (crest a i)| := by
    by_contra! he
    have hm := remaining hc
    rw [(top a i).2,abs_zero,zero_add] at hm
    exact hw.not_ge (hm.trans (j_small hc he.le))
  have hp (t) (h : t ∈ Pulse.leg a i) : 0 ≤ clock a.o κ t :=
    ht.trans (add_le_add_left (a.o.T_le (a.starts i) h.1) _)
  have he := hp _ (right_mem_Icc.mpr (a.chain i).ordered.le)
  obtain ⟨x,hx,hx'⟩ := cross hc he two_pos hh
  have hu : x ∈ Pulse.leg a i := ⟨hc.1.trans hx.1,hx.2⟩
  obtain ⟨y,hy,hy'⟩ := cross hu he (by norm_num : (0:ℝ) < 4)
    (by linarith only [hp x hu,hx'])
  have hv : y ∈ Pulse.leg a i := ⟨hu.1.trans hy.1,hy.2⟩
  exact ⟨x,y,⟨hx.1,hx.2,hx'.le⟩,⟨hx.1.trans hy.1,hy.2,
    show |a.o.s y| ≤ clock a.o κ y / 2 by linarith only [hp y hv,hy']⟩,
    hy.1,(along hu).trans hx',(along hv).trans hy'⟩

theorem Cuts.leg (h : Cuts a κ i x y) (ht : t ∈ Icc x y) : OnLeg a κ i t := by
  refine ⟨h.first.after.trans ht.1,ht.2.trans h.last.before,?_⟩
  have hu (z) (hz : z ∈ Icc x y) : z ∈ arc a (i+1) :=
    ⟨by rw [begin_succ]; exact h.first.after.trans hz.1,
      hz.2.trans (h.last.before.trans (top a (i+1)).1.1.le)⟩
  have hm := rise a (i+1) (hu x (left_mem_Icc.mpr h.order)) (hu t ht) ht.1
  dsimp only at hm
  rw [Pulse.flip,neg_mul,neg_mul,neg_le_neg_iff] at hm
  have hl : t ∈ Pulse.leg a i := ⟨h.first.mem.1.trans ht.1,ht.2.trans h.last.before⟩
  rw [← along hl]
  exact hm.trans (h.half.le.trans (div_le_div_of_nonneg_right
    (add_le_add_left (a.o.T_le h.first.active ht.1) _) (by norm_num)))

theorem phi_le (ht : o.a ≤ t) : o.φ t ≤ o.h t ^ 2 := by
  have hh := o.constraint ht
  unfold Orbit.e at hh
  linarith only [hh,sq_nonneg (o.p t),sq_nonneg (o.j t),sq_nonneg (o.h t - 2*o.n t)]

theorem Cuts.suppression (h : Cuts a κ i x y) (hh : a.H i ≤ 1)
    {K : ℝ} (hk : 0 < K)
    (hg : 4*a.o.n x - 2*a.H (i+1) + K * (a.o.n x/2 + a.v (i+1)) ≤ 0) :
    log (a.o.φ y) ≤ -K * clock a.o κ y / 4 := by
  have he : Flux.logTwist a.o y + K * distance a κ i y ≤
      Flux.logTwist a.o x + K * distance a κ i x := by
    refine decreases (f := fun t => Flux.logTwist a.o t + K * distance a κ i t) h.order ?_
    intro t ht
    have hu := h.leg ht
    have ha := hu.active
    have hd : HasDerivAt (distance a κ i) (a.o.n t/2 + inward a i t) t :=
      (((a.o.dT ha).add_const κ).div_const 2).sub ((a.o.flow _ ha).hs.const_mul _)
    refine ⟨_,(Flux.dlogTwist ha).add (hd.const_mul K),?_⟩
    have hn := a.o.n_le h.first.active ht.1
    have hv : a.H (i+1) ≤ a.o.h t := a.o.h_le ha hu.before
    linarith only [hn,hv,hg,mul_le_mul_of_nonneg_left hn hk.le,
      mul_le_mul_of_nonneg_left hu.speed_bounds.2 hk.le]
  have hp : a.o.h x ≤ 1 := (a.o.h_le (a.starts i) h.first.mem.1).trans hh
  have hf := log_nonpos (a.o.φpos h.first.active).le
    ((phi_le h.first.active).trans (by nlinarith [a.o.hpos h.first.active]))
  unfold Flux.logTwist distance at he
  rw [h.half,h.quarter] at he
  linarith only [he,hf]

end
end Tidal.Landing
