import Tidal.AreaWave.Derivatives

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

theorem satisfies : Weaver.Equations 1 (world r q v) p := by
  have ha := a_pos v (place r p)
  have he := placed g.source.radius hp
  refine ⟨?_,?_,?_,?_,?_,?_,g.G_R hp,?_⟩
  · change 0 < lapse r v (place r p)
    rw [lapse,he]
    positivity
  · rw [g.β_R hp,g.U_R hp,g.A_R hp,g.U_x hp,g.A_x hp,g.β_exp hp,Weaver.h,g.root hp]
    simp only [world,read,scale,he,E,exp4,neg_mul,exp_neg]
    field_simp
    ring
  · rw [g.β_x hp,g.U_R hp,g.A_R hp,g.U_x hp,g.A_x hp]
    simp only [world,read,scale,he,J,exp4,neg_mul,exp_neg]
    field_simp
    ring
  · rw [g.α_R hp,g.β_exp hp]
    simp only [world,read]
    field_simp
  · rw [g.U_RR hp,g.U_xx hp,g.U_R hp,g.U_x hp,g.A_R hp,g.A_x hp,g.α_R hp,g.α_x hp]
    simp only [world,read,lapse,scale,he,exp4,neg_mul,exp_neg]
    field_simp
    ring
  · rw [g.A_RR hp,g.A_xx hp,g.A_R hp,g.A_x hp,g.U_R hp,g.U_x hp,g.α_R hp,g.α_x hp]
    simp only [world,read,lapse,scale,he]
    field_simp
    ring
  rw [g.H_R hp,g.β_exp hp,g.root hp]
  field_simp

omit hp in
theorem develop : Development 1 1 (world r q v) :=
  ⟨reading r g.sm_length g.loop_length,reading r g.sm_shift g.loop_shift,
    reading r g.sm_lapse g.loop_lapse,reading r g.sm_potential g.loop_potential,
    reading r g.sm_first g.loop_first,reading r g.sm_second g.loop_second,
    fun hr => g.satisfies hr⟩

omit hp in
theorem slice : (world r q v).slice r = q := by
  have hh (x : ℝ) : place r (r,x) = (0,x) := by simp [place]
  have h1 : (fun x => rad (world r q v).U (r,x)) = q.Ur := by
    funext x
    rw [g.U_R (p := (r,x)) g.source.radius,read,hh,(g.ready x).2.2.1]
    simp only [area,neg_zero,exp_zero,mul_one]
    have := g.source.radius
    field_simp
  have h2 : (fun x => rad (world r q v).A (r,x)) = q.Ar := by
    funext x
    rw [g.A_R (p := (r,x)) g.source.radius,read,hh,(g.ready x).2.2.2.2.1]
    simp only [length,primitive_zero,neg_mul,exp_neg]
    field_simp
  have h3 : (fun x => lapse r v (0,x)) = q.α := by
    funext x
    simp only [lapse,g.initial_a,area,neg_zero,exp_zero,mul_one]
    rw [mul_div_cancel_left₀ _ g.source.radius.ne',sq_sqrt (g.source.lapse x).le]
  have h4 : (fun x => potential r v (0,x)) = q.β := by
    funext x
    rw [potential,(g.ready x).2.1]
    simp only [area,neg_zero,exp_zero,mul_one]
    ring
  unfold Weaver.Metric.slice
  rw [h1,h2]
  simp only [world,read,hh,h3,h4,length,shift,firstForm,secondForm,primitive_zero]

end Frame

theorem existence : Weaver.Existence := by
  intro r q h
  obtain ⟨_,s⟩ := prepare h
  obtain ⟨v,hv,hc⟩ := global_wave s
  have g : Frame r q v := ⟨h,hv,hc⟩
  exact ⟨world r q v,g.develop,g.slice⟩

end
end Tidal.AreaWave
