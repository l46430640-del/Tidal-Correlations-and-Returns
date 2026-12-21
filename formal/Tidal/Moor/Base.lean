import Tidal.Moor.Ready
import Tidal.Meridian.Gradient
import Tidal.Tiling.Actual

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Moor
noncomputable section
open scoped NNReal

open Real Weighted Collar Amplify AreaWave Evolve
open scoped ContDiff ENat
variable {a b x y z t s P A κ θ B C w h δ ν c r ε q : ℝ} {o : Turn.Orbit}
  {k m : ℕ} {p d : Piece} {f g : Row} {v u : Sheet} {K J : Set ℝ}
open Meridian Landing Takeoff

theorem radial (ht : o.a ≤ t) (κ c θ : ℝ) :
    data (clock o κ t) (base o (exp κ) c t θ) = arc o κ θ t := by
  funext x
  have hc := (Frame.cone_pos (o.s t) (θ+exp κ*x))
  have hn := o.npos ht
  have he := ((Frame.dcone (hasDerivAt_const x (o.s t)) (angle_deriv θ (exp κ) x)).log hc.ne').fun_neg
  have hr := area ht κ
  simp only [data,Piece.U,base,original,circle,twist,he.deriv,arc,Meridian.image,Frame.pose,
    log_sqrt (o.φpos ht).le,logSpeed,Turn.Orbit.j,Frame.spin]
  rw [neg_add,exp_add,neg_neg,exp_log hc,exp_neg (log _),exp_log hc,← hr]
  congr 1 <;> field_simp
  ring

theorem energy_radial (ht : o.a ≤ t) (κ θ x : ℝ) :
    0 < energy (arc o κ θ t) x := by
  have hn := o.npos ht
  have he : 0 < o.e t := (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos ht))).mp (o.amp_pos ht)
  have hu := Frame.angle_unit (o.s t) (θ+exp κ*x)
  have hp := mul_pos (div_pos he (sq_pos_of_pos hn)) (zero_lt_one.trans_eq hu.symm)
  apply lt_of_lt_of_eq hp
  obtain ⟨hw,hy,hm,hz⟩ := unpack (v := arc o κ θ t) (x := x) (by unfold arc Meridian.image; rfl)
  rw [energy,hw,hy,hm,hz]
  simp only [Turn.Orbit.e,Frame.pose]
  ring

theorem outside (hp : 0 < P) (hf : b-a ≤ P) (i : ℤ) : a-i*P ∉ Ioo a b := by
  intro h
  rcases le_or_gt 0 i with hi|hi
  · exact h.1.not_ge (sub_le_self _ (mul_nonneg (by exact_mod_cast hi) hp.le))
  have hi' : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
  linarith only [h.2,hf,mul_le_mul_of_nonneg_right hi' hp.le]

theorem replacement (hp : 0 < P) (hf : b-a ≤ P) (ht : o.a ≤ t)
    (hr : Tiling.Replacement o κ (exp κ) c t θ a b P h δ B r C ε m q J p K) :
    Ready P (data (clock o κ t) p) := by
  apply data_ready hr.valid hr.loop hp
  refine ⟨a,?_⟩
  have he := at_point (hr.support _ (outside hp hf)) (clock o κ t)
  rw [radial ht] at he
  simpa only [energy,W,Y,M,N,he] using energy_radial ht κ θ a

end
end Tidal.Moor
