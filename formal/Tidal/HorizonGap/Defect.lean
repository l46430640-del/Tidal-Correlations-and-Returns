import Tidal.Homogeneous.Family
import Tidal.LongWave.Sequence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.HorizonGap
noncomputable section
open scoped NNReal

open Real Turn Homogeneous Quadrature Landing Reduced Horizon LongWave
open scoped ENNReal
variable {o : Orbit} {g G : World} {A B C P L κ c θ F t s u x a b δ α β : ℝ}
  {R V : ℝ → ℝ}

/-- This combination measures the departure from the vertical density
equation. The terms containing the entire angular energy cancel in its
derivative. -/
def defect (o : Orbit) (t : ℝ) :=
  o.e o.a-o.e t-4*o.n t*(o.h o.a-o.h t)

theorem d_defect (ht : o.a ≤ t) :
    HasDerivAt (defect o) (2*o.φ t*(o.h o.a-o.h t)) t := by
  apply (((o.de ht).const_sub (o.e o.a)).sub
    (((o.flow _ ht).hn.const_mul 4).mul ((o.dh ht).const_sub _))).congr_deriv
  ring

theorem strict_heat (ht : o.a < t) : o.h t < o.h o.a := by
  by_contra! hh
  have hs (s : ℝ) (hu : s ∈ Ioo o.a t) : o.s s = 0 := by
    have he : o.h =ᶠ[𝓝 s] fun _ => o.h o.a :=
      (isOpen_Ioo.eventually_mem hu).mono fun _ hv =>
        le_antisymm (o.h_le le_rfl hv.1.le) (hh.trans (o.h_le hv.1.le hv.2.le))
    have hd := (o.dh hu.1.le).deriv
    rw [he.deriv_eq,deriv_const] at hd
    have hj : o.j s = 0 := by nlinarith
    have hz := (mul_eq_zero.mp hj).resolve_left (o.rpos hu.1.le).ne'
    rcases lt_trichotomy 0 (o.s s) with h|h|h
    · exact False.elim ((sinh_pos_iff.mpr h).ne' hz)
    · exact h.symm
    exact False.elim ((sinh_neg_iff.mpr h).ne hz)
  obtain ⟨s,ha,hb⟩ := exists_between ht
  have he : o.s =ᶠ[𝓝 s] fun _ => 0 := (isOpen_Ioo.eventually_mem (show s ∈ Ioo o.a t
    from ⟨ha,hb⟩)).mono hs
  exact o.simple ha.le (hs _ ⟨ha,hb⟩) (by rw [← (o.flow _ ha.le).hs.deriv,
    he.deriv_eq,deriv_const])

theorem strict_defect (ht : o.a < t) : 0 < defect o t := by
  have hh : StrictMonoOn (defect o) (Ici o.a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun _ hs => (d_defect hs).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro u hu
    have he : o.a < u := hu
    rw [(d_defect he.le).deriv]
    exact mul_pos (mul_pos two_pos (o.φpos he.le)) (sub_pos.mpr (strict_heat he))
  exact (show 0 = defect o o.a by simp [defect]).trans_lt
    (hh (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht)

theorem nonnegative (ht : o.a ≤ t) : 0 ≤ defect o t := by
  rcases ht.eq_or_lt with rfl|h
  · simp [defect]
  exact (strict_defect h).le

theorem at_most (ht : o.a ≤ t) : defect o t ≤ o.e o.a - o.e t :=
  sub_le_self _ (mul_nonneg (mul_pos (by norm_num) (o.npos ht)).le
    (sub_nonneg.mpr (o.h_le le_rfl ht)))

end
end Tidal.HorizonGap
