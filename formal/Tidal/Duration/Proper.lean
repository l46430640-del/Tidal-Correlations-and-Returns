import Tidal.Duration.Area

open Set Filter Topology Real
namespace Tidal.Duration
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

variable {o : Orbit} {C t s : ℝ} {a : Mark} {p : ℝ → Plane} {θ : ℝ → ℝ} {u : ℝ → Velocity}

def stop (o : Orbit) (θ : ℝ → ℝ) (u : ℝ → Velocity) := limUnder atTop (proper o θ u)
def left (o : Orbit) (θ : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) := stop o θ u-proper o θ u t

theorem finishes (h : Tail o C) (v : Geodesic o θ u) :
    Tendsto (proper o θ u) atTop (𝓝 (stop o θ u)) ∧
    ∀ t ≥ 0, 0 < left o θ u t ∧ left o θ u t ≤ o.R t := by
  have hf : ∀ s ≥ 0, ∀ t ≥ s, |proper o θ u s-proper o θ u t| ≤ o.R s-o.R t := by
    intro s hs t ht
    apply variation ht
    intro y hy
    have hu := hs.trans hy.1
    have hx := v.zero.le.trans hu
    refine ⟨_,_,v.dproper hu,(o.flow _ hx).hR,?_⟩
    rw [abs_of_pos (v.rate_pos hu),neg_mul,neg_neg]
    exact (div_le_self (lapse_pos hx _).le (Velocity.spatial (v.unit _ hu)).1).trans
      (lapse_le h hx _)
  obtain ⟨b,hb,he⟩ := convergence (vanishes_R o) hf
  unfold left stop
  rw [hb.limUnder_eq]
  refine ⟨hb,fun t ht => ⟨sub_pos.mpr ?_,by linarith only [(abs_le.mp (he t ht)).1]⟩⟩
  have hx : 0 ≤ t+1 := by linarith
  have hl : proper o θ u (t+1) ≤ b := ge_of_tendsto hb
    ((eventually_ge_atTop (t+1)).mono fun _ hh => v.strict.monotoneOn hx (hx.trans hh) hh)
  exact (v.strict ht hx (by linarith)).trans_le hl


theorem vanishes (h : Tail o C) (v : Geodesic o θ u) :
    Tendsto (left o θ u) atTop (𝓝 0) := by
  have he := (finishes h v).1
  have hh := he.const_sub (stop o θ u)
  rw [sub_self] at hh
  exact hh

theorem order (v : Geodesic o θ u) : StrictAntiOn (left o θ u) (Ici 0) :=
  fun _ hx _ hy hxy => sub_lt_sub_left (v.strict hx hy hxy) _

theorem drift_le (h : Tail o C) (ht : o.a ≤ t) (a : Mark) : drift o a t ≤ 4*M a := by
  have hb : budget o t ≤ 2 := by
    unfold budget reach
    exact mul_le_of_le_one_right two_pos.le (exp_le_one_iff.mpr (by linarith only [(h.large _ ht).1]))
  rw [drift,mul_comm]
  gcongr
  · exact (M_pos a).le
  linarith only [hb,h.energy _ ht,o.n_lt ht]

def cap (a : Mark) (ρ : ℝ) := |ρ|+4*M a+width a

theorem cap_pos (a : Mark) (ρ : ℝ) : 0 < cap a ρ := by
  have := M_pos a
  unfold cap Liouville.width
  positivity

theorem packet_bound (h : Tail o C) (hp : Flight o a p) (ht : 0 ≤ t) :
    packet o a p t ≤ cap a (p 0 1) := by
  have hx := hp.zero.le.trans ht
  have hw : 0 < width a := by have := M_pos a; unfold Liouville.width; positivity
  refine (W_le h hx a (p t 0) (p t 1)).trans
    (add_le_add ?_ (mul_le_of_le_one_left hw.le (h.energy _ hx)))
  have hd : 0 ≤ drift o a t := mul_nonneg (M_pos a).le
    (add_nonneg (reach_pos _).le (mul_nonneg two_pos.le (o.npos hx).le))
  have hl := abs_sub_abs_le_abs_sub (p t 1) (p 0 1)
  have he := momentum_drift h hp le_rfl ht
  rw [abs_sub_comm] at he
  linarith only [he,hl,hd,drift_le h hp.zero.le a]

theorem bound (h : Tail o C) (v : Geodesic o θ u) (ht : 0 ≤ t) :
    base o t (θ t)*(u t).G ≤ cap (given o 0 (θ 0) (u 0)) (transverse o 0 (θ 0) (u 0)) := by
  have he := packet_bound h (v.flight 0) ht
  have hb := base_pos (v.zero.le.trans ht) (θ t)
  conv_lhs => rw [v.representation 0 ht]
  simp only [frameAt,mul_div_cancel₀ _ hb.ne']
  exact he

theorem lower_time (h : Tail o C) (v : Geodesic o θ u) {B : ℝ}
    (hb : ∀ t ≥ 0, base o t (θ t)*(u t).G ≤ B) (hs : 0 ≤ s) :
    lower o s ≤ 2*B*left o θ u s := by
  have hm {t : ℝ} (ht : s ≤ t) : lower o s-lower o t ≤ 2*B*(proper o θ u t-proper o θ u s) := by
    have he := deriv_compare (f := fun y => -lower o y) (g := fun y => 2*B*proper o θ u y)
        ht fun y hy => by
      have hu := hs.trans hy.1
      have hx := v.zero.le.trans hu
      refine ⟨_,_,(dlower hx).neg,(v.dproper hu).const_mul _,?_⟩
      have hl := lower_le h hx (θ y)
      have hz := lower_pos hx
      have hg := (v.unit y hu).1
      rw [neg_neg,rate,← mul_div_assoc,le_div_iff₀ hg]
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (third h hx) hz.le) hg.le,
        mul_le_mul_of_nonneg_right hl hg.le,
        mul_le_mul_of_nonneg_left (hb y hu) (lapse_pos hx (θ y)).le]
    linarith
  have he := le_of_tendsto_of_tendsto ((lower_zero h).const_sub (lower o s))
    (((finishes h v).1.sub_const (proper o θ u s)).const_mul (2*B))
    ((eventually_ge_atTop s).mono fun _ ht => hm ht)
  rwa [sub_zero] at he

end
end Tidal.Duration
