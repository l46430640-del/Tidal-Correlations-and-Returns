import Tidal.Quadrature.Rates

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Quadrature
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Evolve
open scoped ContDiff ENat
variable {A B P t x κ θ c : ℝ} {F G Q : Scalar} {v : Sheet} {p : Collar.Piece}
  {o : Turn.Orbit} {f : ℝ → ℝ}
variable {R : Row} {j : Fin 6} {r : Point}
open Amplify

def factor (F : Scalar) (r : Point) := exp (-(r.1+F r))
def flux (F : Scalar) (v : Sheet) (r : Point) := factor F r*u v r

theorem flux_smooth (h : Driven v (fun _ => 1) P) (hf : Smooth P F) :
    Smooth P (flux F v) := by
  refine ⟨(contDiff_fst.add hf.smooth).neg.exp.mul (sm_u h).smooth,fun t x => ?_⟩
  have he : F (t,x+P) = F (t,x) := hf.loop _ _
  have hu : u v (t,x+P) = u v (t,x) := (sm_u h).loop _ _
  simp only [cut,flux,factor,he,hu]

theorem sm_a (h : Driven v (fun _ => 1) P) : ContDiff ℝ ∞ (a v) := (h.field 0).exp

theorem sm_y (h : Driven v (fun _ => 1) P) : ContDiff ℝ ∞ (y v) :=
  ((h.field 2).sub (h.field 3)).div_const 2

theorem sm_z (h : Driven v (fun _ => 1) P) : ContDiff ℝ ∞ (z v) :=
  ((h.field 4).sub (h.field 5)).div_const 2

theorem slope_f (h : Driven v (fun _ => 1) P) (hf : Smooth P F)
    (ht : ∀ p, Along p T F (w v p)) (hi : ∀ x, ang F (A,x) = y v (A,x)/a v (A,x))
    (r : Point) : ang F r = y v r/a v r := by
  apply equal (G := fun p => y v p/a v p) (diff_smooth hf.smooth _)
    ((sm_y h).div (sm_a h) (fun p => (a_pos v p).ne')) _ hi
  intro p
  refine ⟨_,mix hf.smooth.contDiffAt (.of_forall ht)
    (value (q := AreaWave.X) (sm_w h).smooth.contDiffAt),?_⟩
  apply ((Ty h p).div (Ta h p) (a_pos v p).ne').eq
  have := a_pos v p
  unfold ang AreaWave.X
  field_simp
  ring

theorem slope_q (h : Driven v (fun _ => 1) P) (hf : Smooth P F) (hq : Smooth P Q)
    (ht : ∀ p, Along p T F (w v p)) (hx : ∀ p, ang F p = y v p/a v p)
    (hu : ∀ p, Along p T Q (flux F v p))
    (hi : ∀ x, ang Q (A,x) = factor F (A,x)*z v (A,x)/a v (A,x))
    (r : Point) : ang Q r = factor F r*z v r/a v r := by
  have hd : ContDiff ℝ ∞ (factor F) := (contDiff_fst.add hf.smooth).neg.exp
  apply equal (G := fun p => factor F p*z v p/a v p) (diff_smooth hq.smooth _)
    ((hd.mul (sm_z h)).div (sm_a h) (fun p => (a_pos v p).ne')) _ hi
  intro p
  have hp : Along p AreaWave.X (factor F) (factor F p * (-(0+y v p/a v p))) := by
    apply (((Along.radius p AreaWave.X).add (value hf.smooth.contDiffAt)).neg.exp).eq
    rw [show diff AreaWave.X F p = _ from hx p]; rfl
  have hm : Along p T (factor F) (factor F p * (-(1+w v p))) :=
    ((Along.radius p T |>.add (ht p)).neg.exp)
  refine ⟨_,mix hq.smooth.contDiffAt (.of_forall hu)
    (hp.mul (value (sm_u h).smooth.contDiffAt)),?_⟩
  apply (((hm.mul (Tz h p)).div (Ta h p) (a_pos v p).ne')).eq
  have := a_pos v p
  unfold ang AreaWave.X
  field_simp
  ring

end
end Tidal.Quadrature
