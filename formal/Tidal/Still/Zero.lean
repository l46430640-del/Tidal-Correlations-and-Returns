import Tidal.Still.Late

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
theorem fall (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0) (ht : 0 ≤ t) :
    ∃ b c, HasDerivAt (fun t => p t 1) b t ∧
      HasDerivAt (Mild.barrier o) c t ∧ |b| ≤ -c := by
  have hx := hp.zero.le.trans ht
  obtain ⟨v,hd,he⟩ := Mild.decreases hx
  refine ⟨_,_,(Uniqueness.flow hp hm hk ht).2.1,hd,?_⟩
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (scale_pos hx),abs_of_pos (o.rpos hx)]
  apply (mul_le_of_le_one_right (mul_pos (o.rpos hx) (scale_pos hx)).le (push_le ..)).trans
  linarith only [he]

theorem barrier_pos (ht : o.a ≤ t) : 0 < Mild.barrier o t :=
  mul_pos (mul_pos (by norm_num) (div_pos (o.rpos ht) (o.hpos ht))) (scale_pos ht)

theorem scaled (ht : o.a ≤ t) :
    |vertical o p t| ≤ 4*(o.R t/o.h t) ↔ |p t 1| ≤ Mild.barrier o t := by
  rw [Uniqueness.vertical,abs_div,abs_of_pos (scale_pos ht),div_le_iff₀ (scale_pos ht)]
  rfl

theorem transverse (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (hz : Tendsto (fun t => p t 1) atTop (𝓝 0)) (ht : 0 ≤ t) :
    |vertical o p t| ≤ 4*(o.R t/o.h t) := by
  have he := future_bound (s := t) hz
    ((eventually_ge_atTop o.a).mono fun _ hx => (barrier_pos hx).le)
    fun _ hu => fall hp hm hk (ht.trans hu)
  rw [sub_zero] at he
  exact (scaled (hp.zero.le.trans ht)).mpr he

theorem finite (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (hz : p u 1 = 0) (ht : 0 ≤ t) (hu : t ≤ u) :
    |vertical o p t| ≤ 4*(o.R t/o.h t) := by
  have he := variation (f := fun t => p t 1) (g := Mild.barrier o)
    hu fun _ hv => fall hp hm hk (ht.trans hv.1)
  rw [hz,sub_zero] at he
  exact (scaled (hp.zero.le.trans ht)).mpr
    (he.trans (sub_le_self _ (barrier_pos (hp.zero.le.trans (ht.trans hu))).le))

end
end Tidal.Still
