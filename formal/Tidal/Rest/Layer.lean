import Tidal.Rest.Modes

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

variable {ι : Type} {s : Scale ι} {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t u : ι → ℝ} {k x : ι → ℝ} {δ ε σ : ℝ} {H K X : s.K}

namespace Fit
variable (f : Fit s o θ t k x H K X ε) (w : Quiet o θ v)
  (r : Local s o t H) (hd : Depth s θ t δ)
include f w r hd

theorem square (hu : Beyond s o t u) :
    ∃ b, Read s (fun i => lapse o (u i) (θ (u i))/lapse o (t i) (θ (t i))) b ∧
      Read s (fun i => kernel (k i) (x i) (elapsed o (t i) (u i))) b := by
  obtain ⟨_,ha,hb⟩ := f.single w r hd hu (by simp : |(1:ℝ)| = 1)
  obtain ⟨_,hc,he⟩ := f.single w r hd hu (by simp : |(-1:ℝ)| = 1)
  have ha' := (ha.add hc).congr
    ((r.active hu).mono fun i hi => Rest.split hi θ (t i))
  have hb' := hb.add he
  obtain ⟨b,hr,he'⟩ := ha'.of_square
  have hp := hr.nonneg (by
    filter_upwards [r.active hu,r.starts] with i hi ht
    exact (div_pos (lapse_pos hi _) (lapse_pos ht.active _)).le)
  obtain ⟨m,hm,hm',hh'⟩ := hb'.sqrt (by
    filter_upwards [f.range] with i hi
    have hn (σ : ℝ) (hs : |σ| = 1) : 0 ≤ mode (k i) (x i) (σ*ε) (elapsed o (t i) (u i)) := by
      have hx : |σ*ε*x i| ≤ 1 := by
        rw [abs_mul,abs_mul,hs,f.sign,one_mul,one_mul,abs_of_nonneg hi.x₀]; exact hi.x₁
      exact mul_nonneg (by linarith only [(abs_le.mp hx).1]) (exp_pos _).le
    exact add_nonneg (hn _ (by simp)) (hn _ (by simp)))
  rw [(sq_eq_sq₀ hm' hp).mp
    (hh'.trans he'.symm)] at hm
  refine ⟨b,hr,hm.congr (.of_forall fun i => ?_)⟩
  rcases (abs_eq zero_le_one).mp f.sign with h|h
  · simp [h,kernel]
  simp [h,kernel,add_comm]

theorem signal (hu : Beyond s o t u) :
    Read s (fun i => Particle.rate o θ v (u i)*(o.h (t i)/lapse o (t i) (θ (t i)))-
      kernel (k i) (x i) (elapsed o (t i) (u i))*o.h (t i)) 0 := by
  obtain ⟨b,hb,he⟩ := f.square w r hd hu
  have hg := (w.slow r hd hu).G
  refine (((hb.div hg one_ne_zero).mul r.sound).eq_of_sub (he.mul r.sound)
    (by rw [div_one])).congr ?_
  exact .of_forall fun _ => by unfold Particle.rate; ring

theorem part_time :
    Read s (fun i => (proper o θ v (edge s (fun _ => o) t i)-proper o θ v (t i))*
      (o.h (t i)/lapse o (t i) (θ (t i)))-area (k i) (x i) (s.height i/32)) 0 := by
  let a i := o.h (t i)/lapse o (t i) (θ (t i))
  have hc := r.change (f := fun i y =>
    proper o θ v y*a i-area (k i) (x i) (elapsed o (t i) y))
    (g := fun i y => Particle.rate o θ v y*a i-
      kernel (k i) (x i) (elapsed o (t i) y)*o.h (t i)) r.terminal (by
      filter_upwards [r.starts] with i hi y hy
      have hd : HasDerivAt (elapsed o (t i)) (o.h (t i)) y := by
        simpa only [mul_one] using! (((hasDerivAt_id' y).sub_const (t i)).const_mul (o.h (t i)))
      exact ((w.deriv _ (w.zero.ge.trans (hi.active.trans hy.1))).mul_const (a i)).sub
        ((darea _ _ _).comp y hd)) (fun _ hy => f.signal w r hd hy)
  refine hc.congr ?_
  filter_upwards [r.starts] with i hi
  have he : elapsed o (t i) (t i) = 0 := by simp [elapsed]
  rw [edge,elapsed_end hi.active,he,initial]
  unfold a; ring

theorem total_time (hu : ∀ᶠ i in s.u, edge s (fun _ => o) t i ≤ u i) :
    ∃ b > 0, Read s (fun i => integral (k i) (x i)) b ∧
      Read s (fun i => Duration.left o θ v (t i)*(o.h (t i)/lapse o (t i) (θ (t i)))) b ∧
      Read s (fun i => (proper o θ v (u i)-proper o θ v (t i))*
        (o.h (t i)/lapse o (t i) (θ (t i)))) b := by
  obtain ⟨b,hb,he,ha⟩ := value f.range
  have hi := ((f.part_time w r hd).add ha).add
    ((remote w.toClock r hd (.of_forall fun _ => le_rfl)).mul r.sound)
  rw [zero_add,zero_mul,add_zero] at hi
  have hf := hi.sub ((remote w.toClock r hd hu).mul r.sound)
  rw [zero_mul,sub_zero] at hf
  refine ⟨b,hb,he,hi.congr ?_,hf.congr ?_⟩
  all_goals exact .of_forall fun _ => by unfold Duration.left; ring

end Fit

end
end Tidal.Rest
