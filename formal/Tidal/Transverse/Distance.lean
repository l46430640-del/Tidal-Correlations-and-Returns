import Tidal.Transverse.Force

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

def U (a b : Orbit) (t : ℝ) :=
  (a.p t-b.p t)^2 + (a.n t-b.n t)^2 + (a.h t-b.h t)^2
def V (a b : Orbit) (t : ℝ) :=
  (a.T t-b.T t)^2 + (a.s t-b.s t)^2 + (ψ a t-ψ b t)^2
def w (a b : Orbit) (L t : ℝ) := (S a t+S b t)/L
def D (a b : Orbit) (L t : ℝ) := U a b t + w a b L t^2*V a b t

variable {a b : Orbit} {t u L : ℝ}

theorem wpos (ha : a.a ≤ t) (hb : b.a ≤ t) (hl : 0 < L) : 0 < w a b L t :=
  div_pos (add_pos (spos ha) (spos hb)) hl

theorem dpos (a b : Orbit) (L t : ℝ) : 0 ≤ D a b L t := by unfold D U V; positivity

private theorem young (x y z : ℝ) :
    (|x|+|y|+|z|)^2 ≤ 3*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (|x|-|y|),sq_nonneg (|y|-|z|),sq_nonneg (|z|-|x|),
    sq_abs x,sq_abs y,sq_abs z]

theorem dist_bound (a b : Orbit) (L t : ℝ) :
    X a b t^2 ≤ 3*D a b L t ∧ (w a b L t * Y a b t)^2 ≤ 3*D a b L t ∧
    2*w a b L t*X a b t*Y a b t ≤ 3*D a b L t := by
  have hu : X a b t^2 ≤ 3*U a b t := young ..
  have hv : Y a b t^2 ≤ 3*V a b t := young ..
  have hp : 0 ≤ w a b L t^2 * V a b t := by unfold V; positivity
  have hq : 0 ≤ U a b t := by unfold U; positivity
  unfold D
  refine ⟨?_,?_,?_⟩ <;> linarith only [hu,hp,hq,
    mul_le_mul_of_nonneg_left hv (sq_nonneg (w a b L t)),
    sq_nonneg (X a b t - w a b L t*Y a b t)]

private theorem triple {f g h : ℝ → ℝ} {x y z M : ℝ}
    (hf : HasDerivAt f x t) (hg : HasDerivAt g y t) (hh : HasDerivAt h z t)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) :
    ∃ v, HasDerivAt (fun u => f u^2 + g u^2 + h u^2) v t ∧
      v ≤ 2*(|f t| + |g t| + |h t|)*M := by
  have aux (q r : ℝ) (hr : |r| ≤ M) : q*r ≤ |q| * M := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  refine ⟨_,((hf.pow 2).add (hg.pow 2)).add (hh.pow 2),?_⟩
  norm_num
  linarith only [aux (f t) x hx,aux (g t) y hy,aux (h t) z hz]

theorem dU (ha : a.a ≤ t) (hb : b.a ≤ t)
    (hra : a.R t ≤ a.n t) (hrb : b.R t ≤ b.n t) :
    ∃ v, HasDerivAt (U a b) v t ∧ v ≤ 2*X a b t*(4*(K a t+K b t)*Y a b t) := by
  obtain ⟨h1,h2,h3⟩ := force_bound ha hb hra hrb
  have qa := a.flow _ ha
  have qb := b.flow _ hb
  exact triple (qa.hp.sub qb.hp) (qa.hn.sub qb.hn) ((a.dh ha).sub (b.dh hb)) h1 h2 h3

theorem dV (ha : a.a ≤ t) (hb : b.a ≤ t) :
    ∃ v, HasDerivAt (V a b) v t ∧ v ≤ 2*Y a b t*(4*X a b t) := by
  refine triple ((a.dT ha).sub (b.dT hb)) ((a.flow _ ha).hs.sub (b.flow _ hb).hs)
    ((dψ ha).sub (dψ hb)) ?_ ?_ ?_ <;> unfold X <;> rw [abs_le] <;> constructor <;>
    linarith only [le_abs_self (a.p t-b.p t),neg_le_abs (a.p t-b.p t),
      le_abs_self (a.n t-b.n t),neg_le_abs (a.n t-b.n t),
      le_abs_self (a.h t-b.h t),neg_le_abs (a.h t-b.h t)]

theorem dD (ha : a.a ≤ t) (hb : b.a ≤ t)
    (hra : a.R t ≤ a.n t) (hrb : b.R t ≤ b.n t) (hl : 0 < L) :
    ∃ v, HasDerivAt (D a b L) v t ∧
      w a b L t * v ≤ 12*(K a t+K b t + w a b L t^2)*D a b L t := by
  obtain ⟨x,hx,hx'⟩ := dU ha hb hra hrb
  obtain ⟨y,hy,hy'⟩ := dV ha hb
  have hw : HasDerivAt (w a b L) ((-K a t + -K b t)/L) t :=
    ((dS ha).add (dS hb)).div_const L
  have hp := wpos ha hb hl
  have hk := add_pos (kpos ha) (kpos hb)
  have hv : 0 ≤ V a b t := by unfold V; positivity
  have h0 : 0 ≤ (K a t+K b t)/L := (div_pos hk hl).le
  have h1 := (dist_bound a b L t).2.2
  refine ⟨_,hx.add ((hw.pow 2).mul hy),?_⟩
  simp only [Pi.pow_apply, Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [← neg_add, neg_div]
  linarith only [mul_le_mul_of_nonneg_left hx' hp.le,
    mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ w a b L t^3),
    mul_nonneg (sq_nonneg (w a b L t)) (mul_nonneg h0 hv),
    mul_le_mul_of_nonneg_left h1 (add_nonneg hk.le (sq_nonneg (w a b L t)))]

end
end Tidal.Transverse
