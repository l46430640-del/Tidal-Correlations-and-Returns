import Tidal.Precision.Index

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b σ : s.K}
  {v : ι → Velocity} {ℓ : ι → ℝ} {low : Bool}

theorem model_of (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (p : Fast s v σ) (hl : ∀ᶠ i in s.u, 0 < ℓ i)
    (hz : z ≠ 0) (he : (point H P h z).re = Pencil.center a b (mate low a b))
    (hq : Read s (fun i => shape (screen r ℓ v i) low) q)
    (hcut : ∀ᶠ i in s.u, cut low (r i)) :
    ∃ D : s.K, Model s (screen r ℓ v) (fun i => Optics.amp (v i)) D := by
  obtain ⟨hg,D,hd,hs,hw⟩ := fringe m e p hl hz he hq
  have hb : ∀ᶠ i in s.u, early (screen r ℓ v i) = low := by
    filter_upwards [m.valid,hl,p.timelike,hcut] with i hi hℓ hv hc
    rw [early,screen,Boost.index hv hi hℓ]
    cases low
    · exact decide_eq_false (not_lt.mpr (zero_le_one.trans (show finish (r i) from hc).2.le))
    exact decide_eq_true (show passage (r i) from hc).2
  have hp : ∀ᶠ i in s.u, 0 < Optics.amp (v i) :=
    p.timelike.mono fun i hi => div_pos one_pos hi.1
  refine ⟨D,hd,p.inverse,hp,hg.congr ?_,hs.congr ?_,half p.inverse hp hd hw⟩
  all_goals filter_upwards [hb] with i hi; simp only [hi,instrument]

variable {b₀ : Train} {a₀ : Mark} {p : ℝ → Plane}
  {C : ℝ} {j : ι → ℕ} {t : ι → ℝ}

theorem crossing (w : Traveller b₀.o a₀ p C) (r : Visit s b₀ j t C)
    (he : ∀ᶠ i in s.u, event (sampleAt b₀ p (t i))) :
    ∃ D : s.K, Model s (fun i => imageAt b₀ a₀ p (t i))
      (fun i => Optics.amp (Particle.velocity b₀.o a₀ p (t i))) D := by
  obtain ⟨low,hc⟩ : ∃ low : Bool, ∀ᶠ i in s.u, cut low (sampleAt b₀ p (t i)) := by
    rcases s.u.em (fun i => passage (sampleAt b₀ p (t i))) with hp|hp
    · exact ⟨true,hp⟩
    exact ⟨false,(he.and hp).mono fun _ hi => hi.1.resolve_left hi.2⟩
  obtain ⟨x,h,z,n,hv,hm,hr⟩ := r.read p
  obtain ⟨_,hf⟩ := w.boost hr hr.initial
  obtain ⟨hz,hy,_,_,hq⟩ := Visit.calibrate hv hf.timelike low hc
  exact model_of hm hv.sweep hf (r.light p) hz hy hq hc

end
end Tidal.Precision
