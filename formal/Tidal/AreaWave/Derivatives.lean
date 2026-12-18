import Tidal.AreaWave.Coordinates

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

variable {r : ℝ} {q : Weaver.Data} {v : Point → Fin 6 → ℝ}
  {p : Point} {x : ℝ}

namespace Frame
variable (g : Frame r q v) (hp : 0 < p.1)
include g hp

theorem U_RR :
    rad (rad (world r q v).U) p =
      (let j := place r p
       (a v j*ang (y v) j+d v j*w v j+u v j^2-z v j^2+w v j)/(2*p.1^2)) := by
  have hw := g.solve.Tw (p := place r p) (mem_univ _)
  have ha : ContDiffAt ℝ ∞ (area r) (place r p) := by unfold area; fun_prop
  have h2 := mul_pos (show (0:ℝ) < 2 by norm_num) (g.pos (place r p))
  have hs := (g.solve.sm_w (p := place r p) (mem_univ _)).neg.div
    (contDiffAt_const.mul ha) h2.ne'
  refine (twice hp (fun _ h => g.U_R h) T).trans ((radial_value hp hs (hw.neg.div (Tarea.scale 2) h2.ne')).trans ?_)
  rw [placed g.source.radius hp]
  dsimp only
  field_simp
  ring

theorem U_xx :
    ang (ang (world r q v).U) p =
      (let j := place r p
       (a v j*ang (y v) j-y v j*ang (a v) j)/(2*a v j^2)) := by
  have ha := g.solve.sm_a (p := place r p) (mem_univ _)
  have hy := g.solve.sm_y (p := place r p) (mem_univ _)
  have h2 := mul_pos (show (0:ℝ) < 2 by norm_num) (a_pos v (place r p))
  have hs := hy.div (contDiffAt_const.mul ha) h2.ne'
  refine (twice hp (fun _ h => g.U_x h) X).trans ((angle_value hp hs ((value hy).div ((value ha).scale 2) h2.ne')).trans ?_)
  dsimp only
  unfold ang X
  have := a_pos v (place r p)
  field_simp

theorem A_RR :
    rad (rad (world r q v).A) p =
      (let j := place r p
       exp (-2*length q v j)*(a v j*ang (z v) j+d v j*u v j-(1+2*w v j)*u v j+
         y v j*z v j)/p.1) := by
  have hl := ((g.Tlength (place r p)).scale (-2)).exp
  have hu := g.solve.Tu (p := place r p) (mem_univ _)
  have hs := ((contDiffAt_const (c := (-2:ℝ))).mul g.sm_length.contDiffAt).exp.neg.mul
    (g.solve.sm_u (p := place r p) (mem_univ _))
  refine (twice hp (fun _ h => g.A_R h) T).trans ((radial_value hp hs (hl.neg.mul hu)).trans ?_)
  dsimp only
  ring

theorem A_xx :
    ang (ang (world r q v).A) p =
      (let j := place r p
       scale r q v j*(a v j*ang (z v) j-y v j*z v j-z v j*ang (a v) j)/a v j^2) := by
  have ha := g.solve.sm_a (p := place r p) (mem_univ _)
  have hz := g.solve.sm_z (p := place r p) (mem_univ _)
  have he := a_pos v (place r p)
  have hs := (g.sm_scale.contDiffAt.mul hz).div ha he.ne'
  refine (twice hp (fun _ h => g.A_x h) X).trans ((angle_value hp hs (((g.Xscale _).mul (value hz)).div (value ha) he.ne')).trans ?_)
  dsimp only
  unfold ang X
  field_simp
  ring

theorem β_R :
    rad (world r q v).β p = (E v (place r p)-2*d v (place r p))/(4*p.1) := by
  have hl := log_along (Tarea (r := r) (p := place r p)) (g.pos _).ne'
  have hd := (((g.solve.Tb (p := place r p) (mem_univ _)).add
    (hl.scale 2)).add (Along.const _ _ (log 2))).divConst 2
  change rad (read r (potential r v)) p = _
  rw [radial_value hp g.sm_potential.contDiffAt hd,placed g.source.radius hp]
  field_simp
  ring

theorem β_x :
    ang (world r q v).β p = -J v (place r p)/(2*a v (place r p)) := by
  have hl := log_along (Xarea (r := r) (p := place r p)) (g.pos _).ne'
  have hd := (((value (q := X) (g.solve.sm_b (p := place r p) (mem_univ _))).add
    (hl.scale 2)).add (Along.const _ _ (log 2))).divConst 2
  change ang (read r (potential r v)) p = _
  rw [angle_value hp g.sm_potential.contDiffAt hd,zero_div,mul_zero,add_zero,add_zero]
  have he := eq_neg_of_add_eq_zero_left (g.moment (place r p))
  change a v _*diff X _ _ = _ at he
  have ha := a_pos v (place r p)
  field_simp
  linarith

theorem β_exp : exp (2*(world r q v).β p) = 2*d v (place r p)*p.1^2 := by
  change exp (2*potential r v (place r p)) = _
  rw [potential,placed g.source.radius hp,mul_div_cancel₀ _ two_ne_zero,
    exp_add,exp_add,exp_log (by norm_num : (0:ℝ) < 2),two_mul,exp_add,exp_log hp,d]
  ring

theorem root : √((world r q v).α p) = a v (place r p)/p.1 := by
  change √(lapse r v (place r p)) = _
  rw [lapse,placed g.source.radius hp,sqrt_sq (div_pos (a_pos ..) hp).le]

theorem H_R : rad (world r q v).H p = 2*d v (place r p)/a v (place r p) := by
  change rad (read r (secondForm r q v)) p = _
  rw [radial_value hp g.sm_second.contDiffAt (g.Tsecond _),curl,placed g.source.radius hp]
  have := a_pos v (place r p)
  field_simp

theorem G_R : rad (world r q v).G p = -(world r q v).A p*rad (world r q v).H p := by
  change rad (read r (firstForm r q v)) p =
    -shift r q v (place r p)*rad (read r (secondForm r q v)) p
  rw [radial_value hp g.sm_first.contDiffAt (g.Tfirst _),
    radial_value hp g.sm_second.contDiffAt (g.Tsecond _)]
  ring

end Frame

end
end Tidal.AreaWave
