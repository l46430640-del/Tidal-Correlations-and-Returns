import Tidal.Plateau.Triangle

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ} {s : Scale ℕ}

namespace Logbook
open Tilt
variable {f : ℕ → ℝ}

theorem Zoom.screen (r : b.Zoom s) (hf : ∀ i, f i ∈ b.band i) :
    ∀ᶠ i in s.u, Guard.Moments (b.tide (f i)) ∧ 1 < ‖S (body b.a b.θ (f i))‖ ∧
      ‖S (body b.a b.θ (f i))‖ ≤ exp (s.height i) := by
  obtain ⟨X,h,z,n,p,M,l⟩ := (r.visit_at hf).read b.particle
  refine Eventually.and ?_ (signal_size r hf p M)
  let ℓ i := Frame.lapse b.a.o (f i) (b.θ (f i))
  by_cases hm : moving b.a.o 0 (b.θ 0) (b.v 0)
  · have w := represent b.track.tail b.geodesic hm
    have h₀ := balance (ℓ := ℓ) (v := fun i => replica b.a.o 0 b.θ b.v (f i))
      r hf p M (.inl (w.boost l l.initial))
    filter_upwards [h₀] with i hi
    rw [tide,← image_eq b.geodesic 0 (b.dated (hf i))]
    exact hi
  have w := Rest.exceptional b.track.tail b.geodesic hm
  have hg : Rest.Depth s b.θ f b.d :=
    ⟨b.clear,.of_forall fun i => ((b.track.full _).speed _ (b.within_arc (hf i))).1⟩
  exact balance (ℓ := ℓ) r hf p M (.inr (w.slow l hg l.initial))

theorem entire (b : Logbook A C x) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ t ∈ b.band i, Guard.Moments (b.tide t) ∧
      1 < ‖S (body b.a b.θ t)‖ ∧ ‖S (body b.a b.θ t)‖ ≤ exp (K*log (b.area i)) := by
  let _ : ∀ i, Nonempty (b.band i) := fun i => ⟨⟨_,b.last_in i⟩⟩
  obtain ⟨K,hK,h⟩ := b.uniform (P := fun i => b.band i) (R := fun _ t k =>
    Guard.Moments (b.tide t) ∧ 1 < ‖S (body b.a b.θ t)‖ ∧ ‖S (body b.a b.θ t)‖ ≤ exp k)
    (fun _ _ _ _ h hi => ⟨hi.1,hi.2.1,hi.2.2.trans (exp_le_exp.mpr h)⟩) (by
      intro s r p
      filter_upwards [r.screen (f := fun i => (p i).1) (fun i => (p i).2),
        s.top.eventually (eventually_gt_atTop 0)] with i hi hh
      exact ⟨hi.1,hi.2.1,hi.2.2.trans (exp_le_exp.mpr (by linarith only [hh]))⟩)
  exact ⟨K,hK,h.mono fun _ hi _ ht => hi ⟨_,ht⟩⟩

end Logbook

theorem Actual.moments {g : Weaver.Metric} (p : Actual g b) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      1 < ‖f.signal g τ‖ ∧ ‖f.signal g τ‖ ≤ exp (K*log (b.area i)) ∧
      Guard.Moments (f.weyl g τ) := by
  obtain ⟨K,hk,h⟩ := b.entire
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with i hi f τ ht
  obtain ⟨hm,hτ⟩ := b.between ht
  have hu := b.dated hm
  obtain ⟨hb,hl,hr⟩ := hi _ hm
  have he : ‖f.signal g τ‖ = ‖S (body b.a b.θ (b.parameter τ))‖ := by
    exact (congrArg norm (hτ ▸ p.raw f hu)).trans (Gauge.norm _ _)
  refine ⟨hl.trans_eq he.symm,he.trans_le hr,?_⟩
  rw [Axes.weyl,Axes.matrix,Gauge.rest_change _ _ (f.ortho _ hu) (b.geodesic.unit _ hu),
    p.measurement _ hu]
  exact hb.triad (Gauge.rotation (f.ortho _ hu) (b.geodesic.unit _ hu) (f.time _ hu)) _

theorem Actual.safe_band {g : Weaver.Metric} (p : Actual g b) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      1 < ‖f.signal g τ‖ ∧ ‖f.signal g τ‖ ≤ exp (K*log (b.area i)) ∧
      ∀ a : ℂ, a ≠ 0 → Guard.Protects (a • f.weyl g τ) := by
  obtain ⟨K,hk,h⟩ := p.moments
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with i hi f τ ht
  obtain ⟨hl,hr,hb⟩ := hi f τ ht
  refine ⟨hl,hr,fun a ha => Guard.protects (hb.scale a).1 ?_⟩
  rw [Tides.units ha]
  exact hl.le

end
end Tidal.Letter
