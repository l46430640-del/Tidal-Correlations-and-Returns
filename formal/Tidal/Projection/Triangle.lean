import Tidal.Projection.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {a b d : Z R}

theorem gaps (h : a = -(b+d)) : ns (a^2+b^2+d^2) =
    2*((ns a-ns b)^2+(ns b-ns d)^2+(ns d-ns a)^2) := by
  rw [h]
  simp only [ns_eq,sq,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

theorem strict (h : Guard.Fits a b d) :
    0 < ns a+ns b+ns d ∧ ns (a^2+b^2+d^2) < (ns a+ns b+ns d)^2 := by
  obtain ⟨l,hl,ha,hb,hd,ht⟩ := h.band
  refine ⟨by linarith,?_⟩
  rcases le_or_gt (6*l) (ns a+ns b+ns d) with hs | hs
  · exact ht.trans_le (by nlinarith only [hs,hl])
  rw [gaps h.zero]
  have hh := mul_pos (sub_pos.mpr hs) (show 0 < ns a+ns b+ns d-2*l by linarith)
  linarith only [hh,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd),
    mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ha)]

theorem balanced (h : a = -(b+d)) (hn : a^2+b^2+d^2 = 0) :
    ns (a^3+b^3+d^3) = (ns a+ns b+ns d)^3/3 := by
  have ht := gaps h
  rw [hn,show ns (0:Z R) = 0 by simp] at ht
  have ha : ns a = ns b := by
    apply sub_eq_zero.mp
    exact eq_zero_of_pow_eq_zero (n := 2) (by
      linarith [sq_nonneg (ns a-ns b),sq_nonneg (ns b-ns d),sq_nonneg (ns d-ns a)])
  have hb : ns b = ns d := by
    apply sub_eq_zero.mp
    exact eq_zero_of_pow_eq_zero (n := 2) (by
      linarith [sq_nonneg (ns a-ns b),sq_nonneg (ns b-ns d),sq_nonneg (ns d-ns a)])
  rw [pow_succ a 2,pow_succ b 2,pow_succ d 2,sq,sq,sq,Guard.cubic_ns h,ha,hb]
  ring

end
end Tidal.Projection
