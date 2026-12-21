import Tidal.Mild.Coefficients

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mild
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u x L s κ : ℝ}

variable {p J E u H n φ : ℝ}

theorem trade (hl : 0 < L) (hu : |u| ≤ L) (he : J^2 ≤ E) :
    -(L/8*J^2*E) ≤ 2*L*n^2*p^2+u*n*p*J^2 := by
  have hm : -(L*|n*p|) ≤ u*n*p := by
    rw [mul_assoc]
    exact neg_le.mp ((le_abs_self (-(u*(n*p)))).trans (by
      rw [abs_neg,abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)))
  have hs : 0 ≤ 2*n^2*p^2 - |n*p| *J^2 + J^2*E/8 := by
    nlinarith only [sq_nonneg (4*|n*p|-J^2),sq_abs (n*p),
      mul_le_mul_of_nonneg_left he (sq_nonneg J)]
  linarith only [mul_nonneg hl.le hs,mul_le_mul_of_nonneg_right hm (sq_nonneg J)]

theorem Large.kinetic (h : Large L) (hp : 0 ≤ φ) (hn : 0 ≤ n)
    (hc : 4*n*(H-n) = E+φ) (he : 0 < E) (hj : J^2 ≤ E) (hs : |s| ≤ L+1) :
    slope L*p^2-L/8*J^2 ≤
      ((4*slope L*H-n*L+3*n*s^2/(2*L^2))*n*p^2+D L*s*n*p*J^2)/E := by
  have hl := h.pos
  have hk : 0 < slope L := lt_of_lt_of_le (by positivity) h.steep
  have ha : (slope L*E+2*L*n^2) ≤ (4*slope L*H-n*L+3*n*s^2/(2*L^2))*n := by
    linarith only [congrArg (fun v => slope L*v) hc,
      mul_nonneg hk.le hp,mul_le_mul_of_nonneg_right h.steep (sq_nonneg n),
      show 0 ≤ 3*n*s^2/(2*L^2)*n by positivity]
  rw [le_div_iff₀ he]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg p),
    trade (n := n) (p := p) hl (h.reserve hs).2.1 hj]

theorem force (R s : ℝ) : |s| *(R*sinh s)^2 ≤ s*R^2*sinh s*cosh s := by
  have h : |sinh s| ≤ cosh s := by
    rw [← sq_le_sq₀ (abs_nonneg _) (cosh_pos _).le,sq_abs,cosh_sq]; linarith
  have hu : |s| *|sinh s| = s*sinh s := by
    rw [← abs_mul,abs_of_nonneg]
    rcases le_total 0 s with hp|hp
    · exact mul_nonneg hp (sinh_nonneg_iff.mpr hp)
    exact mul_nonneg_of_nonpos_of_nonpos hp (sinh_nonpos_iff.mpr hp)
  rw [mul_pow,← sq_abs (sinh s)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ R^2*|s| *|sinh s| by positivity),
    congrArg (fun x => R^2*x*cosh s) hu]

theorem potential (ht : o.a ≤ t) (h : Large (span o t)) :
    span o t/4*o.j t^2 - o.e t/2 ≤
      B (span o t)*(o.s t*o.R t^2*sinh (o.s t)*cosh (o.s t)) - A (span o t)/2*o.j t^2 := by
  let L := span o t
  have hb : B L*(o.e t/L^2) ≤ o.e t := by
    have he := wave_pos ht
    have hl := h.pos
    have hs : B L ≤ L^2 := h.smaller.trans (le_self_pow₀ h.one (by decide))
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ (L^2)]
    exact mul_le_mul_of_nonneg_right hs he.le
  have hv : |o.s t| *o.j t^2 ≤ _ := force (o.R t) (o.s t)
  have he : B L*(L-log L)-A L/2 = 3*log L^2 := by unfold A B; ring
  unfold L at hb he
  linarith only [hb,mul_le_mul_of_nonneg_left hv h.bpos.le,
    mul_le_mul_of_nonneg_left (wall ht h.pos) h.bpos.le,
    mul_le_mul_of_nonneg_right h.half (sq_nonneg (o.j t)),
    congrArg (fun v => v*o.j t^2) he, mul_nonneg (sq_nonneg (log (span o t))) (sq_nonneg (o.j t))]

end
end Tidal.Mild
