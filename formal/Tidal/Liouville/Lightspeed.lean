import Tidal.Liouville.Endpoints

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

open Tidal.Data Tidal.Frame
variable {o : Orbit} {C t : ℝ} {a : Mark} {p : ℝ → Plane} {q : Plane}

def packet (o : Orbit) (a : Mark) (p : ℝ → Plane) (t : ℝ) :=
  (back o t).W a (p t 0) (p t 1)

theorem F_le (ht : o.a ≤ t) (x : ℝ) : (back o t).F x ≤ o.R t+2*o.h t := by
  rw [F_eq]
  have he := (abs_cos_le_one x)
  have hj : |(back o t).J| < o.h t := o.j_lt ht
  linarith only [C_upper ht,hj,neg_le_abs ((back o t).J*cos x),
    show |(back o t).J*cos x| ≤ |(back o t).J| by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) he]

theorem F_three (h : Tail o C) (ht : o.a ≤ t) (x : ℝ) : (back o t).F x ≤ 3 :=
  (F_le ht x).trans (by linarith only [h.energy _ ht,R_le_one h ht])

def width (a : Mark) := 2+3*|a.m|+M a

theorem mass_le (h : Tail o C) (ht : o.a ≤ t) (a : Mark) (x : ℝ) :
    (back o t).mass a x ≤ (o.h t*width a)^2 := by
  have hr := R_le_one h ht
  have hf := F_three h ht x
  have hl := (L_le a (back o t) x).trans (bounds h ht a).2
  have hp := F_pos x (back_good ht)
  have hx : |a.m*(back o t).F x| ≤ 3*|a.m| := by
    rw [abs_mul,abs_of_pos hp,mul_comm]
    gcongr
  have hw := M_pos a
  unfold mass
  rw [mul_pow (o.h t)]
  apply mul_le_mul _ _ (by have := o.rpos ht; change 0 ≤ o.R t*_+_+_; positivity)
    (sq_nonneg _)
  · exact (sqrt_le_iff.mp (phi_le ht)).2
  have ha := sq_le_sq.mpr (hl.trans (le_abs_self _))
  have hb := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hc := (mul_le_of_le_one_left hp.le (show (back o t).R ≤ 1 from hr)).trans hf
  unfold width
  nlinarith only [ha,hb,hc,hw,abs_nonneg a.m,mul_nonneg hw.le (abs_nonneg a.m)]

theorem W_le (h : Tail o C) (ht : o.a ≤ t) (a : Mark) (x ρ : ℝ) :
    (back o t).W a x ρ ≤ |ρ|+o.h t*width a := by
  have hw : 0 < width a := by have := M_pos a; unfold width; positivity
  have hh := o.hpos ht
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [W_sq a x ρ (back_good ht)]
  nlinarith only [mass_le h ht a x,sq_abs ρ,mul_nonneg (abs_nonneg ρ) (mul_pos hh hw).le]

theorem Arrives.packet_limit (hq : Arrives o a p q) (h : Tail o C) :
    Tendsto (packet o a p) atTop (𝓝 |q 1|) := by
  have hρ := (tendsto_pi_nhds.mp hq.tends 1).abs
  have hub := hρ.add ((vanishes_h h).mul_const (width a))
  rw [zero_mul,add_zero] at hub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hρ hub ?_ ?_
  · exact (eventually_ge_atTop o.a).mono fun _ ht => (rho_lt _ _ _ (back_good ht)).le
  exact (eventually_ge_atTop o.a).mono fun _ ht => W_le h ht _ _ _

def Fast (u : ℝ → Velocity) :=
  Tendsto (fun t => (u t).G) atTop atTop ∧
  Tendsto (fun t => (u t).x/(u t).G) atTop (𝓝 0) ∧
  Tendsto (fun t => (u t).y/(u t).G) atTop (𝓝 0) ∧
  (Tendsto (fun t => (u t).b/(u t).G) atTop (𝓝 1) ∨
   Tendsto (fun t => (u t).b/(u t).G) atTop (𝓝 (-1)))

theorem Arrives.fast (hq : Arrives o a p q) (h : Tail o C) (hne : q 1 ≠ 0) :
    Fast (velocity o a p) := by
  let u := velocity o a p
  have hw := hq.packet_limit h
  have hb : Tendsto (fun t => |(u t).b/(u t).G|) atTop (𝓝 1) := by
    have ht := ((tendsto_pi_nhds.mp hq.tends 1).div hw (abs_ne_zero.mpr hne)).abs
    rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr hne)] at ht
    exact ht.congr' ((eventually_ge_atTop o.a).mono fun _ hs => congrArg _ (angular_eq hs a _ _))
  have hs := tendsto_const_nhds (x := (1:ℝ)) |>.sub (hb.pow 2)
  rw [one_pow,sub_self] at hs
  have hz : Tendsto (fun t => √(1-|(u t).b/(u t).G|^2)) atTop (𝓝 0) := by
    simpa using hs.sqrt
  have hi (v : ℝ → ℝ) (hv : ∀ t, v t^2 ≤ 1+(u t).x^2+(u t).y^2) :
      Tendsto (fun t => v t/(u t).G) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop o.a] with t ht
    have hu : (u t).unit := unit ht a _ _
    have hp := hu.1
    apply le_sqrt_of_sq_le
    simp only [Function.comp_apply]
    rw [sq_abs,sq_abs,div_pow,div_pow,
      le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity)]
    linarith only [hv t,hu.2]
  refine ⟨?_,hi _ (by intro t; nlinarith [sq_nonneg (u t).y]),
    hi _ (by intro t; nlinarith [sq_nonneg (u t).x]),?_⟩
  · have hg := hi (fun _ => 1) (by intro t; nlinarith [sq_nonneg (u t).x,sq_nonneg (u t).y])
    have hd := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg,(eventually_ge_atTop o.a).mono fun t ht =>
        show 0 < 1/(u t).G from one_div_pos.mpr (unit ht a _ _).1⟩)
    simpa [Function.comp_def,u] using hd
  have ht := ((tendsto_pi_nhds.mp hq.tends 1).div hw (abs_ne_zero.mpr hne))
  have hm : Tendsto (fun t => (u t).b/(u t).G) atTop (𝓝 (q 1/|q 1|)) :=
    ht.congr' ((eventually_ge_atTop o.a).mono fun _ hs => angular_eq hs a _ _)
  rcases lt_or_gt_of_ne hne with hn|hn
  · right
    rwa [abs_of_neg hn,div_neg,div_self hne] at hm
  left
  rwa [abs_of_pos hn,div_self hne] at hm

theorem lightspeed (h : Tail o C) (h0 : o.a = 0) (a : Mark) :
    ∀ᵐ v ∂volume, Fast (velocity o a (path o a v)) :=
  (generic h h0 a).mono fun v hv => (arrival h h0 a v).fast h hv.1

end
end Tidal.Liouville
