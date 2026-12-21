import Tidal.Ribbon.Bounds

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ribbon
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave
open scoped ENNReal
variable {C L a b d δ t s u T r A p : ℝ} {x y z : State} {U : Set State}
  {v w : Screen} {D : Datum} {K : Set Datum} {m : ℕ}

def strip (T b : ℝ) := {x : State | x 0 ∈ Ico T (T+b) ∧ b ≤ State.n x}

theorem measurable_strip (T b : ℝ) : MeasurableSet (strip T b) :=
  ((measurable_pi_apply 0) measurableSet_Ico).inter (measurableSet_le measurable_const
    ((measurable_pi_apply 3).exp))

theorem wander (hb : 0 < b) (T : ℝ) : Wandering (strip T b) :=
  wandering (a := T) hb fun _ hx => ⟨hx.1.1,hx.1.2,hx.2⟩

namespace Crossing
variable (hx : Crossing x T a C r)
include hx

theorem active (ha : 0 < a) : Active x :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha.trans_le hx.axial)) (sq_nonneg _)

theorem short (h : Bounds a b C) (w : Width a b C r) (hT : 0 ≤ T) (ht : t ∈ Icc 0 r) :
    State.h (flow t x) ≤ C ∧ a/2 ≤ flow t x 2 ∧ flow t x ∈ strip T b := by
  have hz := hx.active h.speed
  have hc := one_pos.trans_le h.heat
  have hu := hT.trans hx.start.1
  have hd := (drift hz hu hx.heat ht.1).trans
    (mul_le_mul_of_nonneg_left ht.2 (by unfold constant; positivity))
  rw [dist_eq_norm] at hd
  have he (i : Fin 5) : |flow t x i-x i| ≤ constant C*r :=
    (norm_le_pi_norm (flow t x-x) i).trans hd
  have hp : a/2 ≤ flow t x 2 := by linarith [(abs_le.mp (he 2)).1,w.move,hx.axial]
  obtain ⟨ht',hh⟩ := elapsed hz ht.1
  have hh' := hh.trans hx.heat
  exact ⟨hh',hp,⟨hx.start.1.trans ht',by linarith [(abs_le.mp (he 0)).2,w.time,hx.start.2]⟩,
    mass_lower h hh' hp⟩

theorem forward (h : Bounds a b C) (w : Width a b C r) (hT : 0 ≤ T) (ht : t ∈ Ioc 0 r) :
    0 < flow t x 1 := by
  have hd := deriv_compare (f := fun s => (a/2)*s) (g := fun s => flow s x 1) ht.1.le
    (fun s hs => ⟨_,_,(hasDerivAt_id' s).const_mul _,hasDerivAt_pi.mp (dflow x hs.1) 1,
      by rw [mul_one]; exact (hx.short h w hT ⟨hs.1,hs.2.trans ht.2⟩).2.1⟩)
  rw [flow_zero,hx.node,mul_zero,sub_zero,sub_zero] at hd
  exact (mul_pos (half_pos h.speed) ht.1).trans_le hd

end Crossing

theorem Crossing.hit (hx : Crossing x T a C r) (h : Bounds a b C) (w : Width a b C r)
    (hl : 1 ≤ L) (hd : 16 ≤ δ*L) (hm : threshold m < b)
    (hT : L*width m ≤ T) (ht : t ∈ Icc 0 r) (hb : ¬Balanced δ x) :
    flow t x ∈ reaches (strip T b) (danger C L m) := by
  have hu := (mul_pos (one_pos.trans_le hl) (width_pos m)).le.trans hT
  refine ⟨(hx.short h w hu ht).2.2,?_⟩
  have hn := mass_lower h hx.heat ((half_le_self h.speed.le).trans hx.axial)
  by_contra he
  apply hb
  refine safe (hx.active h.speed) h.heat hl hd (hT.trans hx.start.1) hx.heat (hm.le.trans hn) ?_
  intro s hs hh
  rcases le_total t s with hv|hv
  · exact he ⟨s-t,sub_nonneg.mpr hv,by rw [← flow_add _ (sub_nonneg.mpr hv) ht.1,sub_add_cancel]; exact hh⟩
  have hc := (hx.short h w hu ⟨hs,hv.trans ht.2⟩).2.2.2
  obtain ⟨j,hj⟩ := mem_iUnion.mp hh
  rw [hj.1] at hc
  have hd' : threshold (m+j) ≤ threshold m :=
    exp_le_exp.mpr (by linarith only [width_mono (show m ≤ m+j by omega)])
  exact hm.not_ge (hc.trans hd')

theorem order (hx : Crossing x T a C r) (hy : Crossing y T a C r)
    (h : Bounds a b C) (w : Width a b C r) (hT : 0 ≤ T)
    (ht : t ∈ Ioo 0 r) (hs : s ∈ Ioo 0 r) (he : flow t x = flow s y) : t ≤ s := by
  by_contra! hh
  have hv : t-s ∈ Ioc 0 r := ⟨sub_pos.mpr hh,by linarith [ht.2,hs.1]⟩
  have hh' : flow (t-s) x = y := by
    apply flow_inj hs.1.le
    rw [← flow_add _ hs.1.le hv.1.le,add_sub_cancel,he]
  have hp := hx.forward h w hT hv
  rw [hh',hy.node] at hp
  exact lt_irrefl _ hp

end
end Tidal.Ribbon
