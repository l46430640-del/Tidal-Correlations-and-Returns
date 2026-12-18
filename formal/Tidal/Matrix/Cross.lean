import Tidal.Matrix.Sweep

open Set Filter Topology Real
namespace Tidal.Tides
noncomputable section
open Turn Tidal.Frame Residue Pencil
open scoped Classical

/-! One real signal, independent of orientation, for the two cuts.
Zeros on the interior of a semicircle have opposite signed speeds.
At the endpoints one must check the real part instead. -/

def signal (r : Polar) := r.P*r.ζ*(S r).im
def slope (r : Polar) (v : ℝ) := r.P*r.ζ*(velocity r v).im

def passage (r : Polar) := (S r).im = 0 ∧ (S r).re < 0
def finish (r : Polar) := (S r).im = 0 ∧ 1 < (S r).re
def event (r : Polar) := passage r ∨ finish r

theorem dsignal {o : Orbit} {t : ℝ} {θ : ℝ → ℝ} {v : ℝ}
    (ht : o.a ≤ t) (hθ : HasDerivAt θ (o.R t*v) t)
    (hi : quad (data (pose o t (θ t))) ≠ 0) (he : (S (pose o t (θ t))).im = 0) :
    HasDerivAt (fun u => signal (pose o u (θ u))) (slope (pose o t (θ t)) v) t := by
  have hd := (angle_deriv ht hθ).2
  have hb := imag_deriv (dS ht hθ hi)
  simpa only [he,mul_zero,zero_add] using! (((o.flow t ht).hp.mul hd).mul hb)

section
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {H P q k a b h z : R} (e : Sweep H P q k a b)
include e

theorem Sweep.border (hv : h^2+z^2 = 1) (hq : q ≠ 2) (hz : z = 0) :
    let f := Pencil.S (mu a b (point H P h z))
    0 < f.re ∧ f.re < 1 := by
  have hc := e.circle (e.radius_eq hv)
  have hi : (point H P h z).im = 0 := by simp [point,hz]
  apply inside hc.long _ (by rw [hc.imag,hi]; simp)
  intro he
  have hr := e.radius_eq hv
  rw [ns_eq,(hc.tests.2.mp he),hi] at hr
  rcases hq.lt_or_gt with h|h
  · nlinarith only [hr,e.centers.1,e.centers.2.2,e.end_era h]
  nlinarith only [hr,e.radius,e.no_era h]

theorem Sweep.bounds (hv : h^2+z^2 = 1) (hz : z ≠ 0) :
    -k < (point H P h z).re ∧ (point H P h z).re < k := by
  have hi := right_ne_zero_of_mul (e.direction (h := h) hz).ne'
  have hr := e.radius_eq hv
  rw [ns_eq] at hr
  exact abs_lt.mp (lt_of_pow_lt_pow_left₀ 2 e.radius.le (by rw [sq_abs]; linarith [sq_pos_of_ne_zero hi]))

theorem Sweep.factor (hv : h^2+z^2 = 1) (hz : z ≠ 0) :
    let Z₀ := point H P h z
    ∃ c > 0, P*z*(Pencil.S (mu a b Z₀)).im =
      c*(Z₀.re-center a b a)*(center a b b-Z₀.re) := by
  obtain ⟨c,hc,he⟩ := (e.circle (e.radius_eq hv)).signfactor
  exact ⟨c*(P*z*(point H P h z).im),mul_pos hc (e.direction hz),by rw [he]; ring⟩

theorem Sweep.crossing (hv : h^2+z^2 = 1) (hz : z ≠ 0) (hq : q ≠ 2)
    (hs : (Pencil.S (mu a b (point H P h z))).im = 0) (u : Z R) (hu : u ≠ 0) :
    let Z₀ := point H P h z
    let V := u*(Z₀-cx b)
    let W := u*(Z₀-cx a)
    let L := u*(-ii R*cx (P*z)*Z₀)
    let d := rate (pair V W) (Pencil.prod V W) (dpair V W L L) (dprod V W L L)
    let f := Pencil.S (mu a b Z₀)
    (Z₀.re = center a b a ∧ f = cx (hit (q^2)) ∧ 0 < P*z*d.im) ∨
    (Z₀.re = center a b b ∧ f = cx (era (q^2)) ∧ P*z*d.im < 0 ∧ q < 2) := by
  have hc := e.circle (e.radius_eq hv)
  have he : P*z = 2*H*(point H P h z).im := by
    have := e.pos
    simp only [point]
    field_simp
  have hs' := hc.orientation u hu _ (e.direction hz)
  have hp : 0 < 2*H := by have := e.pos; positivity
  rcases (Pencil.real hc.long (hc.imag_ne (right_ne_zero_of_mul (e.direction hz).ne'))).mp hs with ht|ht
  · refine .inl ⟨hc.tests.1.mp ht,?_,?_⟩
    · rw [hit_value hc.long ht,hc.third,e.ratio]
    exact (show ∀ d : R, 0 < (point H P h z).im*d → 0 < P*z*d from
      fun d hd => by rw [he,mul_assoc]; exact mul_pos hp hd) _ (hs'.1 ht)
  refine .inr ⟨hc.tests.2.mp ht,?_,?_,?_⟩
  · rw [era_value hc.long ht,hc.third,e.ratio]
  · exact (show ∀ d : R, (point H P h z).im*d < 0 → P*z*d < 0 from
      fun d hd => by rw [he,mul_assoc]; exact mul_neg_of_pos_of_neg hp hd) _ (hs'.2 ht)
  by_contra! hn
  exact (e.no_era (hn.lt_of_ne hq.symm)).not_ge
    ((hc.tests.2.mp ht).symm.le.trans (e.bounds hv hz).2.le)
end

end
end Tidal.Tides
