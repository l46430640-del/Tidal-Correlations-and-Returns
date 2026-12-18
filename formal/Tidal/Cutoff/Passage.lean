import Tidal.Sharp.Resolution
import Tidal.Rest.Clock

open Set Filter Topology Real
namespace Tidal.Cutoff
noncomputable section
open Turn Shadow Pulse Tidal.Frame Tides

-- At a negative crossing the distance to the Kasner endpoint
-- has a double zero only at r = 1.
private theorem rim_gap {x : Core ℝ} (h : x.Valid) :
    x.k*(1-x.r)^2 ≤ 6*(x.k-x.first) := by
  have hp := h.pos
  have hr := h.lower
  have hk := h.sweep.radius
  have e : x.k = x.r/(1+x.r^2) := by
    rw [Core.k]
    field_simp
    linarith only [h.law]
  have he : x.α = 1/(1+x.r^2) := by rw [Core.α,Core.q,e]; field_simp
  have hz : x.first = x.k*(x.r^3+5*x.r)/(2*(1+2*x.r^2)) := by
    rw [Core.first,Pencil.center,div_eq_iff h.sweep.sizes.1.ne',Core.β,he,e]
    field_simp
    ring
  have hx : (x.k-x.first)*(2*(1+2*x.r^2)) = x.k*(1-x.r)^2*(2-x.r) := by
    rw [hz]
    field_simp
    ring
  have hb : 2*(1+2*x.r^2) ≤ 6 := by nlinarith [h.upper]
  have hh : x.first < x.k := h.sweep.centers.2.1
  linarith only [hx,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hh.le),
    mul_le_mul_of_nonneg_left (show 1 ≤ 2-x.r by linarith [h.upper])
      (mul_nonneg hk.le (sq_nonneg (1-x.r)))]

private theorem rim_position {x : Core ℝ} {T s θ : ℝ} (h : x.Valid) (ht : 0 < T)
    (hv : 1 ≤ |x.P| * T^2) (hg : 1 ≤ (1-x.r)*T) (hh : x.H ≤ 1)
    (he : 24*T^4 < exp T)
    (hy : |x.y (tilt s θ)-x.first| ≤ exp (-T)) :
    |sin θ| * (1-x.r)^2 ≤ 24*exp (-|s|) := by
  have hk := h.sweep.radius
  have hp := h.pos
  have ha : 1 ≤ 2*x.k*T^2 := by
    have hb : |x.P| ≤ 2*x.k := by
      rw [Core.k,← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg x.P)]
    exact hv.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have hb : exp (-T) ≤ x.k*(1-x.r)^2/12 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hh' := mul_le_mul ha (one_le_pow₀ hg (n := 2)) one_pos.le (by positivity)
    linarith only [hh',mul_le_mul_of_nonneg_left he.le
      (mul_nonneg hk.le (sq_nonneg (1-x.r)))]
  have hc := abs_sub_abs_le_abs_sub (x.y (tilt s θ)) x.first
  rw [abs_of_pos h.split.1,Core.y,abs_div,abs_of_pos (mul_pos two_pos hp),abs_mul,
    mul_div_right_comm,← Core.k] at hc
  have hw : (1-x.r)^2 ≤ 12*(1-|tilt s θ|) := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [rim_gap h,hc,(show |x.P*tilt s θ/(2*x.H)-x.first| ≤ _ from hy),hb]
  obtain ⟨d,hd,hs⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ d*s = |s| := by
    rcases le_total 0 s with hl|hl
    · exact ⟨1,.inl rfl,by rw [one_mul,abs_of_nonneg hl]⟩
    exact ⟨-1,.inr rfl,by rw [neg_one_mul,abs_of_nonpos hl]⟩
  have hu := abs_sub_abs_le_abs_sub d (tilt s θ)
  rw [show |d| = 1 by rcases hd with rfl|rfl <;> norm_num,abs_sub_comm] at hu
  linarith only [mul_le_mul_of_nonneg_left hw (abs_nonneg (sin θ)),
    mul_le_mul_of_nonneg_left hu (abs_nonneg (sin θ)),rim hd hs (θ := θ)]

theorem passagePosition (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ A : ℝ, ∀ (a : Train) (z : ℝ) (j : ℕ → ℕ), Timing.Chain a z j C →
    ∀ (i : ℕ), A ≤ a.T i → ∀ t ∈ arc a (i+1), ∀ θ, δ ≤ |sin θ| →
      Controlled a C → passage (pose a.o t θ) →
      |a.o.s t| ≤ log (24*512^2/δ)+18*log 3+18*log (log (a.T i)) := by
  obtain ⟨A,ha⟩ := Sharp.accuracy C hd (b := 1) le_rfl one_lt_two
  obtain ⟨B,hb⟩ := eventually_atTop.mp (Shadow.dominates one_pos 4 24)
  refine ⟨max A B,fun a z j h i hi t ht θ hθ g he => ?_⟩
  let w : Pulse.Scan C δ := ⟨a,i+1,g,t,θ,ht,hθ⟩
  obtain ⟨hi₁,hi₂⟩ := max_le_iff.mp hi
  have he' := ha w hi₁ (.inl he) Rest.still (by norm_num [Rest.still,Particle.Velocity.unit])
  have hc : |Sharp.position (origin a (i+1)) w.pose| ≤ exp (-(a.T (i+1))) := by
    rw [one_mul] at he'
    exact (le_trans (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      (le_add_of_nonneg_right (abs_nonneg _))).trans he'
  rw [Sharp.position,Sharp.target,if_pos (show passage w.pose from he)] at hc
  have he2 := hb _ (hi₂.trans (a.time_mono.monotone (Nat.le_succ i)))
  rw [one_mul] at he2
  have h1 := one_lt_two.trans_le (g.late.sizes (i+1)).1
  have hp := rim_position (T := a.T (i+1)) (s := a.o.s t) (θ := θ)
    (Tidal.Finite.valid g (i+1)) (zero_lt_one.trans h1) (g.late.speed _) (g.late.gap (i+1))
    (g.late.h_le _) he2 hc
  have hr := ((h.rough _ ((zeroes a).monotone (Nat.zero_le (i+1)))).crossing
    (a.chain (i+1)).left).left
  rw [Flux.reading,Flux.chart_h (a.starts _)] at hr
  change 1/(512*log (a.T (i+1))^9) ≤ |a.r (i+1)-1| at hr
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (a.observed _).2)] at hr
  have hl := log_pos h1
  have hl' : 0 < 512*log (a.T (i+1))^9 := by positivity
  have hu := (mul_le_mul hθ (pow_le_pow_left₀ (one_div_pos.mpr hl').le hr 2)
    (sq_nonneg _) (abs_nonneg _)).trans hp
  have hv := log_le_log (mul_pos hd (pow_pos (one_div_pos.mpr hl') 2)) hu
  rw [log_mul hd.ne' (by positivity),log_pow,log_div one_ne_zero hl'.ne',log_one,
    log_mul (by norm_num : (512:ℝ) ≠ 0) (by positivity),log_pow,log_mul (by norm_num)
    (exp_pos _).ne',log_exp] at hv
  obtain ⟨ht',hc',hb',_⟩ := g.late.sizes i
  have hx := zero_lt_two.trans_le ht'
  have hy := log_pos (one_lt_two.trans_le ht')
  have hT := g.late.time_upper i ht' hc' (a.tall hx.le (g.late.speed i) hb').1
  have hh := log_le_log (zero_lt_one.trans h1) hT
  rw [log_pow] at hh
  have hv' := log_le_log hl hh
  rw [log_mul (by norm_num) hy.ne'] at hv'
  rw [log_div (by norm_num) hd.ne',log_mul (by norm_num) (by norm_num),log_pow]
  push_cast at hv hv' ⊢
  linarith only [hv,hv']

end
end Tidal.Cutoff
