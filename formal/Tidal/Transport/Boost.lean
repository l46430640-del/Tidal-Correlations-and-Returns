import Tidal.Transport.Uniform

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

open Volterra (Exact Through Trajectory)
open Optical (Travel)

variable {B D L M : ℝ} {U : Set Space} {f : ℝ → ℝ}

open Particle.Sky hiding Plane
variable {m k d : ℝ} {p : ℝ → Plane}

def small (o : Orbit) (t : ℝ) := o.a ≤ t ∧ o.R t ≤ 1 ∧ o.h t ≤ 1

theorem late (o : Orbit) : ∀ᶠ t in atTop, ∀ u ≥ t, small o u := by
  have he : ∀ᶠ t in atTop, small o t :=
    (eventually_ge_atTop o.a).and (((vanishes_R o).eventually_le_const one_pos).and
      (o.h_zero.eventually_le_const one_pos))
  obtain ⟨b,hb⟩ := eventually_atTop.mp he
  exact (eventually_ge_atTop b).mono fun _ ht _ hu => hb _ (ht.trans hu)

theorem fast (h : small o t) (hp : Particle.Flight o (Particle.mark o c 0 k) p)
    (hk : 0 ≤ k) (he : Tendsto (fun t => p t 1) atTop (𝓝 (k+2))) :
    1/2 ≤ p t 1 / (Particle.back o t).W (Particle.mark o c 0 k) (p t 0) (p t 1) := by
  obtain ⟨g⟩ := exists_gauge hp.zero c
  obtain ⟨_,hl,hd⟩ := g.kick hp
  obtain ⟨ht,hr,hh⟩ := h
  have hu := hd t (hp.zero ▸ ht)
  rw [tendsto_nhds_unique hl he] at hu
  simp only [gain,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero,sqrt_one,one_mul] at hu
  have hn := o.npos ht
  have hR := o.rpos ht
  have hv : 1+k ≤ p t 1 := by
    have hw := mul_le_one₀ hr (o.hpos ht).le hh
    linarith only [hw,(abs_le.mp hu).1,mul_nonneg hn.le hk]
  have hf : (Particle.back o t).R*(Particle.back o t).F (p t 0) ≤ 3 :=
    (mul_le_of_le_one_left (F_pos _ (back_good ht)).le hr).trans
      ((F_le ht _).trans (by linarith only [hr,hh]))
  have hφ : o.φ t ≤ 1 := by
    simpa using (sqrt_le_iff.mp ((phi_le ht).trans hh)).2
  have hm : (Particle.back o t).mass (Particle.mark o c 0 k) (p t 0) ≤ 3+k^2 := by
    simp only [mass,Particle.mark,Particle.Sky.L,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
      add_zero,sub_zero]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left hf _) (o.φpos ht).le).trans
      (mul_le_of_le_one_left (by positivity) hφ)
  rw [le_div_iff₀ (W_pos _ _ _ (back_good ht))]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by linarith)
  rw [mul_pow,W_sq _ _ _ (back_good ht)]
  nlinarith only [hm,hk,pow_le_pow_left₀ (by linarith : 0 ≤ 1+k) hv 2]

theorem advance (ht : ∀ u ≥ t, small o u)
    (hp : Particle.Flight o (Particle.mark o c 0 k) p) (hk : 0 ≤ k)
    (he : Tendsto (fun t => p t 1) atTop (𝓝 (k+2)))
    (hl : Travel o l) (hx : Tendsto (fun t => p t 0) atTop (𝓝 x)) :
    l/2-horizon o t/2 ≤ x-p t 0 := by
  apply le_of_tendsto_of_tendsto ((hl.limit.div_const 2).sub_const _) (hx.sub_const _)
  filter_upwards [eventually_ge_atTop t] with u hu
  apply deriv_compare (f := fun v => horizon o v/2) (g := fun v => p v 0) hu
  intro v hv
  have ha := ht v hv.1
  have hb := hp.zero.ge.trans ha.1
  refine ⟨_,_,(dhorizon hp.zero hb).div_const _,hp.angular hb,?_⟩
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (fast ha hp hk he) (o.rpos ha.1).le

end
end Tidal.Transport
