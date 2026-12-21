import Tidal.Plateau.Scalar
import Tidal.Ranging.Compare

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ}

namespace Tilt

theorem bounded_spread {σ : ℂ} (h : 1/2 ≤ ‖σ‖) : 0 ≤ spread σ ∧ spread σ ≤ 7 := by
  have hu := Ranging.root_bound σ
  rw [Ranging.weight_eq h,one_mul] at hu
  refine ⟨?_,(le_abs_self _).trans hu⟩
  let d := 27/(4*σ)
  obtain ⟨u,v,w,hg⟩ := sorted d d
  change 0 ≤ spanOf (Root d d)
  rw [span_eq (P := Root d d) one_ne_zero (hg.lower.trans hg.upper)
    (fun t => by simp only [one_mul]; exact hg.roots)]
  positivity

def total (T : ℝ) (z : ℂ) := exp (-2*T) + ‖z‖

theorem total_pos (T : ℝ) (z : ℂ) : 0 < total T z := by unfold total; positivity

end Tilt

namespace Logbook
open Tilt BianchiIX

/-- Transfer the full scalar estimate to the time of the actual
later event. Both readings may be taken anywhere in the closed band. -/
theorem weighted_error (b : Logbook A C x) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ t ∈ b.band i, ∀ σ : ℂ,
      Ranging.weight σ*|spread σ-1-gaussMap^[i] x| ≤ exp (K*log (b.area i))*
        Tilt.total (b.area i) (σ-S (body b.a b.θ t)) := by
  obtain ⟨K,hK,T,h⟩ := Ranging.Point.report C b.clear
  have ht := forward b.era.late
  refine ⟨42*K,by positivity,?_⟩
  filter_upwards [b.band_windows,ht.eventually (eventually_ge_atTop (max 4 T)),
    ht.eventually (Selection.log_dominated 1 (10*K))] with i hw hi hd t hh σ
  have hr (u : ℝ) (hu : u ∈ b.band i) :
      Ranging.Reading b.a (b.j i) u (b.θ u) K := by
    have ha := b.within_arc hu
    exact (h ⟨⟨b.a,b.j i,b.track.toControlled,u,b.θ u,ha,
      ((b.track.full _).speed _ ha).1⟩,hw _ hu,b.in_zone hu,Sensor.sign hu⟩
      (max_le_iff.mp hi).2).read
  have hm := hr t hh
  have hb := hr _ (b.last_in i)
  rw [pow_one] at hd
  have hy := hm.compare hK (max_le_iff.mp hi).1 hd
    ((hw _ (b.last_in i)).retained (b.chain.right i) |>.trans
      (mul_le_mul_of_nonneg_left hb.drift (by norm_num)))
    ((hw t hh).retained (b.chain.right i) |>.trans
      (mul_le_mul_of_nonneg_left hm.drift (by norm_num)))
  simpa only [b.chain.rank,← sub_sub] using! hy.noisy σ

theorem scalar_error (b : Logbook A C x) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ t ∈ b.band i, ∀ σ : ℂ, 1/2 ≤ ‖σ‖ →
      |spread σ-1-gaussMap^[i] x| ≤ exp (K*log (b.area i))*
        Tilt.total (b.area i) (σ-S (body b.a b.θ t)) := by
  obtain ⟨K,hk,h⟩ := b.weighted_error
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with i hi t ht σ hs
  simpa only [Ranging.weight_eq hs,one_mul] using hi t ht σ

end Logbook

namespace Actual
open Tilt BianchiIX

theorem weighted_reading {g : Weaver.Metric} (p : Actual g b) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      ∀ σ : ℂ, Ranging.weight σ*|spread σ-1-gaussMap^[i] x| ≤ exp (K*log (b.area i))*
        (exp (-2*b.area i) + ‖σ-f.signal g τ‖) := by
  obtain ⟨K,hk,h⟩ := b.weighted_error
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with i hi f τ ht σ
  obtain ⟨hb,hτ⟩ := b.between ht
  let e := f.e (b.parameter τ)
  have hc := hi _ hb (Gauge.parity e σ)
  rw [Ranging.weight,Gauge.norm,parity,Tilt.total] at hc
  have he : f.signal g τ = Gauge.parity e (S (body b.a b.θ (b.parameter τ))) :=
    (congrArg (f.signal g) hτ.symm).trans (p.raw f (b.dated hb))
  rw [he,← Gauge.norm e (σ-_),map_sub,Gauge.equiv]
  exact hc

theorem stable_reading {g : Weaver.Metric} (p : Actual g b) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      ∀ σ : ℂ, 1/2 ≤ ‖σ‖ →
      |spread σ-1-gaussMap^[i] x| ≤ exp (K*log (b.area i))*
        (exp (-2*b.area i) + ‖σ-f.signal g τ‖) := by
  obtain ⟨K,hk,h⟩ := p.weighted_reading
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with i hi f τ ht σ hs
  simpa only [Ranging.weight_eq hs,one_mul] using hi f τ ht σ

end Actual

end
end Tidal.Letter
