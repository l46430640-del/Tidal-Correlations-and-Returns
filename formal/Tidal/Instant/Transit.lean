import Tidal.Instant.Layer
import Tidal.Uniqueness.Momentum

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! With the polynomial lower bound on the rescaled momentum,
the packet has a nonzero residue even in the resonant case with
zero limiting transverse momentum. -/

structure Traveller (o : Orbit) (a : Mark) (p : ℝ → Plane) (C : ℝ) : Prop where
  tail : Tail o C
  flight : Flight o a p
  away : Uniqueness.Away o a p

variable {ι : Type} {s : Scale ι} {o : Orbit} {a : Mark} {p : ℝ → Plane}
  {C : ℝ} {t u : ι → ℝ} {H P n : s.K}

abbrev Local (s : Scale ι) (o : Orbit) (t : ι → ℝ) (H : s.K) :=
  Layer s (fun _ => o) t H
abbrev Beyond (s : Scale ι) (o : Orbit) (t u : ι → ℝ) :=
  Inside s (fun _ => o) t u

theorem top (r : Local s o t H) (hu : Beyond s o t u) : Tendsto u s.u atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [r.starts,hu,s.top.eventually (eventually_ge_atTop (o.T (max o.a b)))]
    with i hi hh h₀
  have ha : o.a ≤ u i := hi.active.trans hh.1
  exact (le_max_right o.a b).trans ((o.T_strict.le_iff_le (le_max_left o.a b) ha).mp
    ((h₀.trans hi.large).trans (o.T_le hi.active hh.1)))

namespace Traveller
variable (p₀ : Traveller o a p C) (r : Local s o t H)
include p₀ r

theorem area (hu : Beyond s o t u) : ∃ T, Read s (fun i => o.T (u i)) T := by
  refine bounded (((Read.four s).mul (Read.const s C)).div (r.energy hu) r.pos.ne') ?_
  filter_upwards [r.active hu] with i hi
  have hh := p₀.tail.rough _ hi
  have ht : 0 < o.T (u i) := zero_lt_one.trans hh.time
  have he : o.h (u i) ≤ 4*C/o.T (u i) := by
    rw [← Flux.chart_h hi]
    exact hh.energy
  rw [abs_of_pos ht,le_div_iff₀ (o.hpos hi),mul_comm]
  exact (le_div_iff₀ ht).mp he

theorem energy (hu : Beyond s o t u) :
    ∃ w > 0, Read s (fun i => packet o a p (u i)) w := by
  have ha := r.active hu
  have hp : ∀ᶠ i in s.u, 0 < packet o a p (u i) :=
    ha.mono fun _ h => W_pos _ _ _ (back_good h)
  obtain ⟨w,hw⟩ := of_bound s (f := fun i => packet o a p (u i))
    (a := Duration.cap a (p 0 1)) (by
      filter_upwards [hp,(top r hu).eventually (eventually_ge_atTop 0)] with i hi h
      rw [abs_of_pos hi]
      exact Duration.packet_bound p₀.tail p₀.flight h)
  obtain ⟨K,_,he⟩ := p₀.away
  obtain ⟨T,hT⟩ := p₀.area r hu
  have h₁ := (Read.one s).le (((Read.const s K).mul (hT.pow 4)).mul hw) ((top r hu).eventually he)
  exact ⟨w,(hw.nonneg (hp.mono fun _ h => h.le)).lt_of_ne fun hh => by
    rw [← hh,mul_zero] at h₁; exact zero_lt_one.not_ge h₁,hw⟩

theorem rest_mass (hu : Beyond s o t u) :
    Read s (fun i => (back o (u i)).mass a (p (u i) 0)) 0 := by
  obtain ⟨_,hF⟩ := of_bound s (f := fun i => (back o (u i)).F (p (u i) 0)) (a := 3) (by
    filter_upwards [r.active hu] with i hi
    rw [abs_of_pos (F_pos _ (back_good hi))]
    exact F_three p₀.tail hi _)
  obtain ⟨_,hL⟩ := of_bound s (f := fun i => (back o (u i)).L a (p (u i) 0)) (a := M a)
    ((r.active hu).mono fun i hi => (L_le a _ _).trans (bounds p₀.tail hi a).2)
  obtain ⟨hr,_,_,hf⟩ := r.wall hu
  have he := hf.mul (((hr.mul hF).add (((Read.const s a.m).mul hF).pow 2)).add (hL.pow 2))
  rw [zero_mul] at he
  exact he

theorem momentum (hu : Beyond s o t u) {w : s.K}
    (hw : Read s (fun i => packet o a p (u i)) w) :
    ∃ ρ, Read s (fun i => p (u i) 1) ρ ∧ w^2 = ρ^2 := by
  obtain ⟨ρ,hr⟩ := bounded hw (f := fun i => p (u i) 1)
    ((r.active hu).mono fun _ h => (rho_lt _ _ _ (back_good h)).le)
  have he := (hw.pow 2).eq ((hr.pow 2).add (p₀.rest_mass r hu))
    ((r.active hu).mono fun _ h => W_sq _ _ _ (back_good h))
  exact ⟨ρ,hr,by rwa [add_zero] at he⟩

end Traveller

end
end Tidal.Instant
