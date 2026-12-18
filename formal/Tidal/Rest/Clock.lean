import Tidal.Rest.Ceiling

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

structure Clock (o : Orbit) (θ : ℝ → ℝ) (v : ℝ → Velocity) : Prop where
  zero : o.a = 0
  unit : ∀ t ≥ 0, (v t).unit
  deriv : ∀ t ≥ 0, HasDerivAt (proper o θ v) (Particle.rate o θ v t) t

def still : Velocity := ⟨1,0,0,0⟩

variable {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity} {t u : ℝ}

theorem normal_clock (h : o.a = 0) (x : ℝ) : Clock o (fun _ => x) (fun _ => still) := by
  refine ⟨h,fun _ _ => by norm_num [still,Velocity.unit],fun _ ht => primitive_deriv ?_ ht⟩
  intro t ht
  have he : HasDerivAt (fun _ : ℝ => x) (o.R t*0) t := by
    rw [mul_zero]; exact hasDerivAt_const _ _
  exact ((d_lapse (h.le.trans ht) he).continuousAt.div_const _).continuousWithinAt

theorem falling (h : Geodesic o θ v) : Clock o θ v :=
  ⟨h.zero,h.unit,fun _ ht => h.dproper ht⟩

namespace Clock
variable (h : Clock o θ v)
include h

theorem pos (ht : 0 ≤ t) : 0 < Particle.rate o θ v t :=
  div_pos (lapse_pos (h.zero.le.trans ht) _) (h.unit _ ht).1

theorem strict : StrictMonoOn (proper o θ v) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ ht => (h.deriv _ ht).continuousAt.continuousWithinAt
  intro t ht
  rw [(h.deriv _ (interior_subset ht)).deriv]
  exact h.pos (interior_subset ht)

theorem interval (ht : 0 ≤ t) (hu : t ≤ u) :
    proper o θ v u - proper o θ v t ≤ ceiling o t - ceiling o u := by
  apply (le_abs_self _).trans
  rw [abs_sub_comm]
  apply variation hu
  intro x hx
  have ha := ht.trans hx.1
  have hb := h.zero.le.trans ha
  obtain ⟨_,hd,he⟩ := dceiling hb
  refine ⟨_,_,h.deriv _ ha,hd,?_⟩
  rw [abs_of_pos (h.pos ha)]
  exact (div_le_self (lapse_pos hb _).le (Velocity.spatial (h.unit _ ha)).1).trans
    ((light_bound hb _).trans (le_neg.mpr he))

theorem ends : Tendsto (proper o θ v) atTop (𝓝 (Duration.stop o θ v)) := by
  let f (s : ℝ) := proper o θ v (max 0 s)
  have hm : Monotone f := fun x y hu =>
    h.strict.monotoneOn (le_max_left 0 x) (le_max_left 0 y) (max_le_max le_rfl hu)
  have hb : BddAbove (range f) := by
    refine ⟨proper o θ v 0+ceiling o 0,?_⟩
    rintro b ⟨x,rfl⟩
    have hx := le_max_left (0:ℝ) x
    unfold f
    linarith only [h.interval le_rfl hx,ceiling_pos (h.zero.le.trans hx)]
  have ht : Tendsto (proper o θ v) atTop (𝓝 (⨆ x, f x)) :=
    (tendsto_atTop_ciSup hm hb).congr' ((eventually_ge_atTop 0).mono fun i hi => by
      simp only [f,max_eq_right hi])
  rwa [Duration.stop,ht.limUnder_eq]

theorem limit (ht : 0 ≤ t) : 0 < Duration.left o θ v t ∧
    Duration.left o θ v t ≤ ceiling o t := by
  have hx : 0 ≤ t+1 := by linarith
  have hl : proper o θ v (t+1) ≤ Duration.stop o θ v := ge_of_tendsto h.ends
    ((eventually_ge_atTop (t+1)).mono fun _ hh => h.strict.monotoneOn hx (hx.trans hh) hh)
  refine ⟨sub_pos.mpr ((h.strict ht hx (by linarith)).trans_le hl),?_⟩
  apply le_of_tendsto (h.ends.sub_const (proper o θ v t))
  exact (eventually_ge_atTop t).mono fun u hu =>
    (h.interval ht hu).trans (sub_le_self _ (ceiling_pos (h.zero.le.trans (ht.trans hu))).le)

theorem order : StrictAntiOn (Duration.left o θ v) (Ici 0) :=
  fun _ hx _ hy hxy => sub_lt_sub_left (h.strict hx hy hxy) _

end Clock

end
end Tidal.Rest
