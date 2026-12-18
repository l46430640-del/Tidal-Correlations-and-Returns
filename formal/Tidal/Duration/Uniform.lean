import Tidal.Duration.Proper

open Set Filter Topology Real
namespace Tidal.Duration
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

variable {o : Orbit} {C t s : ℝ} {a : Mark} {p : ℝ → Plane} {θ : ℝ → ℝ} {u : ℝ → Velocity}

theorem at_zero (h : Tail o C) (hz : o.a = 0) (hs : o.s 0 = 0) (x : ℝ)
    (v : Velocity) (hv : v.unit) :
    cap (given o 0 x v) (transverse o 0 x v) ≤ 80*v.G := by
  have he : U o 0 x = 1 := by simp [U,root,cone,hs]
  have hy : V o 0 x = o.R 0 := by simp [V,root,cone,hs]
  obtain ⟨hg,hx,hv',hb⟩ := Velocity.spatial hv
  have hm : |first o 0 x v| ≤ v.G := by simpa [Particle.first,he] using hx.le
  have ht : |transverse o 0 x v| ≤ v.G := by
    rw [transverse,abs_mul,abs_of_pos (base_pos hz.le x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((base_le h hz.le x).trans
      ((o.n_lt hz.le).le.trans (h.energy _ hz.le)))).trans hb.le
  have hq : |shear o 0 0 x| ≤ 1 := by
    simp only [shear,hz,sub_self,mul_zero,add_zero,zero_sub,abs_neg,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      ((o.p_lt hz.le).le.trans (h.energy _ hz.le))
  have hk : |second o 0 0 x v| ≤ 2*v.G := by
    unfold Particle.second
    apply (abs_add_le _ _).trans
    rw [hy,abs_mul,abs_of_pos (o.rpos hz.le),abs_mul]
    linarith only [mul_le_of_le_one_left (abs_nonneg v.y) (R_le_one h hz.le),hv',
      mul_le_of_le_one_left (abs_nonneg (Particle.first o 0 x v)) hq,hm]
  have hc : |0-2*o.h o.a| ≤ 2 := by
    rw [zero_sub,abs_neg,abs_mul,abs_of_pos (o.hpos le_rfl),abs_of_pos two_pos]
    linarith only [h.energy o.a le_rfl]
  simp only [cap,Liouville.width,Liouville.M,given,mark]
  linarith only [hm,hk,ht,hg,mul_le_mul_of_nonneg_right hc (abs_nonneg (first o 0 x v))]

theorem uniform (h : Tail o C) (v : Geodesic o θ u) (hs : o.s 0 = 0) (ht : 0 ≤ t) :
    lower o t ≤ 160*(u 0).G*left o θ u t := by
  rw [show 160*(u 0).G = 2*(80*(u 0).G) by ring]
  exact lower_time h v (fun _ ha =>
    (bound h v ha).trans (at_zero h v.zero hs _ _ (v.unit 0 le_rfl))) ht

theorem log_ge_one (h : Tail o C) (ht : o.a ≤ t) : 1 ≤ log (o.T t) := by
  obtain ⟨h1,_,_,h2,_⟩ := h.large _ ht
  have hl : 4 ≤ o.T t := by
    by_contra! he
    have hx := exp_lt_exp.mpr (show (2-3/2)*o.T t < 2 by linarith)
    have he' : exp (2:ℝ) ≤ 16 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      have h4 := exp_le_exp.mpr Flux.log_four.1
      rw [exp_log (by norm_num)] at h4
      nlinarith [exp_pos 1]
    linarith only [h2,hx,he',one_le_pow₀ (show 1 ≤ o.T t by linarith) (n := 8)]
  exact Flux.log_four.1.trans (log_le_log (by norm_num) hl)

def B (C g : ℝ) := 4+8*|C|+160*g

theorem log_lower (ht : o.a ≤ t) :
    -log (lower o t) = 4*o.T t-log (o.φ t) := by
  rw [lower,log_mul (pow_pos (o.rpos ht) _).ne' (o.φpos ht).ne',log_pow,Orbit.T]
  push_cast
  ring

theorem clock_range (h : Tail o C) (v : Geodesic o θ u) (hs : o.s 0 = 0) (ht : 0 ≤ t)
    {g : ℝ} (hg : (u 0).G ≤ g) :
    o.T t ≤ -log (left o θ u t) ∧
    -log (left o θ u t) ≤ B C g*o.T t*log (o.T t)^3 := by
  have hx := v.zero.le.trans ht
  have hT : 1 ≤ o.T t := one_le_two.trans (h.large _ hx).1
  have hl := log_ge_one h hx
  have hp := (finishes h v).2 t ht
  refine ⟨neg_le_neg (log_le_log hp.1 hp.2),?_⟩
  have hg' := (v.unit 0 le_rfl).1
  have he := log_le_log (lower_pos hx) (uniform h v hs ht)
  rw [log_mul (by positivity) hp.1.ne'] at he
  have hf : -log (o.φ t) ≤ 8*|C| *o.T t*log (o.T t)^3 := by
    refine (neg_le_abs _).trans (le_trans (show |log (o.φ t)| ≤ 8*C*o.T t*log (o.T t)^3
      from (h.rough _ hx).twist) ?_)
    have ht' : 0 ≤ o.T t := zero_le_one.trans hT
    gcongr
    exact le_abs_self _
  have ha := one_le_pow₀ hl (n := 3)
  unfold B
  linarith only [log_lower hx,he,hf,log_le_sub_one_of_pos (show 0 < 160*(u 0).G by positivity),
    le_mul_of_one_le_right (zero_le_one.trans hT) ha,hg,
    le_mul_of_one_le_right (hg'.le.trans hg) (one_le_mul_of_one_le_of_one_le hT ha)]

end
end Tidal.Duration
