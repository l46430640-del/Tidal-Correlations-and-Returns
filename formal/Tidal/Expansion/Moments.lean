import Tidal.Vacuum.Match

open Real
namespace Tidal.Expansion
noncomputable section
open Turn Tidal.Frame Vacuum

/-! The trace and the sum of squares can test a proposed triple without
choosing an ordering or a gauge for its eigenvectors. -/

abbrev Three := Matrix (Fin 3) (Fin 3) ℝ

def expansion (r : Polar) : Three :=
  Matrix.of fun i j => -gamma r.rates (space i) Axis.O (space j)

def actualExpansion (g : Weaver.Metric) (o : Orbit) (t x : ℝ) : Three :=
  Matrix.of fun i j => lapse o t x * Vacuum.second g (site o t x) i j

theorem measured {g : Weaver.Metric} {o : Orbit} {t x c : ℝ}
    (s : Weaver.Cylinder g) (ht : o.a ≤ t) (h : Match g o c t x) :
    actualExpansion g o t x = expansion (pose o t x) := by
  ext i j
  simp only [actualExpansion,expansion,Matrix.of_apply,second,neg_div,
    h.coeff s ht,mul_neg]
  rw [mul_div_cancel₀ _ (lapse_pos ht _).ne']

theorem moments {r : Polar} (h : r.valid) :
    (expansion r).trace = r.H - r.P*r.h/2 ∧
    ((expansion r)^2).trace =
      r.H^2 - r.P^2/2 - r.H*r.P*r.h + 3*(r.P*r.h/2)^2 - (r.J*r.ζ)^2/2 := by
  simp [expansion,Matrix.trace,sq,Matrix.mul_apply,Fin.sum_univ_three,space,gamma,tr,Polar.rates]
  constructor
  · ring
  linear_combination -1/2*h.2.1 + r.J^2/2*h.2.2

-- a,b,v stand for the common scale times alpha,beta,signed kappa.
def fits (M : Three) (h a b v : ℝ) :=
  M.trace = v*h + (a-v*h) + (b-v*h) ∧
  (M^2).trace = (v*h)^2 + (a-v*h)^2 + (b-v*h)^2

private theorem residual {r : Polar} {a b v : ℝ}
    (hr : r.valid) (hs : a+b = r.H) (hp : a*b = v^2) (hv : v = r.P/2)
    (hf : fits (expansion r) r.h a b v) : r.J*r.ζ = 0 := by
  have ht := hf.2
  rw [(moments hr).2,← hs,← show 2*v = r.P by linarith] at ht
  apply sq_eq_zero_iff.mp
  linear_combination -2*ht + 4*hp

private theorem tilt_ne {x y : ℝ} (s : ℝ) (h : cos x ≠ cos y) :
    tilt s x ≠ tilt s y := by
  intro e
  rw [tilt,tilt,div_eq_div_iff (cone_pos ..).ne' (cone_pos ..).ne'] at e
  unfold cone at e
  apply h
  linear_combination -e - (cos x-cos y)*cosh_sq_sub_sinh_sq s

/-- Away from a zero, the exact expansion cannot have the displayed Taub
triple at both labels, even with a freely chosen common normalization. -/
theorem notExact {g : Weaver.Metric} {o : Orbit} {t x y c : ℝ}
    (s : Weaver.Cylinder g) (ht : o.a ≤ t) (hs : o.s t ≠ 0)
    (hx : Match g o c t x) (hy : Match g o c t y) (hd : cos x ≠ cos y) (hn : sin x ≠ 0)
    {a b v : ℝ} (hp : a*b = v^2) :
    ¬(fits (actualExpansion g o t x) (tilt (o.s t) x) a b v ∧
      fits (actualExpansion g o t y) (tilt (o.s t) y) a b v) := by
  rw [measured s ht hx,measured s ht hy]
  rintro ⟨h1,h2⟩
  have hx' := (moments (pose_valid ht x)).1.symm.trans h1.1
  have hy' := (moments (pose_valid ht y)).1.symm.trans h2.1
  dsimp only [pose] at hx' hy'
  have hv : v = o.p t/2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (tilt_ne (o.s t) hd))
    linear_combination hx' - hy'
  have hh : a+b = o.h t := by rw [hv] at hx'; linarith only [hx']
  have hz := residual (pose_valid ht x) hh hp hv h1
  exact (mul_ne_zero (mul_ne_zero (o.rpos ht).ne' (sinh_ne_zero.mpr hs))
    (div_ne_zero hn (cone_pos (o.s t) x).ne')) hz

end
end Tidal.Expansion
