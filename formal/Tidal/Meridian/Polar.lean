import Tidal.Meridian.Derivative
import Tidal.Frame.Transport

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Meridian
noncomputable section
open scoped NNReal

open Real Weighted Tidal.Frame Turn
open scoped ContDiff ENat
variable {s θ κ x w t ν φ n P C J U E : ℝ} {o : Orbit} {k : ℕ}
open AreaWave Amplify
variable {r d : Polar} {l : ℝ}

def image (l : ℝ) (r : Polar) : AreaWave.State :=
  pack l (2*(log r.D-log r.n)-log 2) (-(r.P/r.n)*r.h) (-(r.J/r.n)*r.ζ)
    (-(r.J/r.n)*r.h) (r.P/r.n*r.ζ)

def dq (r d : Polar) (a b : ℝ) := (b*r.n-a*d.n)/r.n^2

def change (r d : Polar) (l : ℝ) : AreaWave.State :=
  let p := dq r d r.P d.P
  let j := dq r d r.J d.J
  pack l (2*(d.D/r.D-d.n/r.n)) (-p*r.h+(-(r.P/r.n))*d.h)
    (-j*r.ζ+(-(r.J/r.n))*d.ζ) (-j*r.h+(-(r.J/r.n))*d.h)
    (p*r.ζ+r.P/r.n*d.ζ)

def sign (i : Fin 6) : ℝ := ![0,0,-(1:ℝ),1,-1,1] i

theorem speed (r : Polar) (l : ℝ) (i : Fin 6) :
    speeds (image l r) i = sign i * exp l := by
  fin_cases i <;> simp [speeds,image,pack,sign]

theorem density (hn : 0 < r.n) (hd : 0 < r.D) (l : ℝ) :
    exp (image l r 1) = r.D^2/(2*r.n^2) := by
  simp only [image,pack,Matrix.cons_val_one,Matrix.cons_val_zero]
  rw [exp_sub,exp_log (by norm_num : (0:ℝ) < 2),two_mul,exp_add,exp_sub,exp_log hd,exp_log hn]
  ring

theorem force_pack (l b w y u z : ℝ) :
    force (pack l b w y u z) =
      pack (exp b-1) (2+exp b-(w^2+y^2+u^2+z^2)/2)
        (exp b*w+u^2-z^2) ((exp b-1)*y)
        (exp b*u-(1+w)*u+y*z) (exp b*z+w*z-y*u) := by
  simp only [force,pack]
  simp

theorem change_at {g : ℝ → Polar} {a : ℝ → ℝ} (h : Differentiates g d t)
    (hn : 0 < (g t).n) (hd : 0 < (g t).D) (ha : HasDerivAt a l t) (i : Fin 6) :
    HasDerivAt (fun u => image (a u) (g u) i) (change (g t) d l i) t := by
  have hb := (((h.D.log hd.ne').sub (h.n.log hn.ne')).const_mul 2).sub_const (log 2)
  have hp := h.P.div h.n hn.ne'
  have hj := h.J.div h.n hn.ne'
  have hw := hp.fun_neg.mul h.h
  have hy := hj.fun_neg.mul h.ζ
  have hm := hj.fun_neg.mul h.h
  have hz := hp.mul h.ζ
  fin_cases i
  · exact ha
  · exact hb
  · exact hw.add hy
  · exact hw.sub hy
  · exact hm.add hz
  · exact hm.sub hz

end
end Tidal.Meridian
