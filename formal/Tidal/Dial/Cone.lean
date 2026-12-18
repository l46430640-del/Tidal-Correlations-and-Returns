import Tidal.Dial.Capture
import Tidal.Cost.Nearest

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

open Cost
variable {g : Weaver.Metric} {A C x : ℝ} {b : Logbook A C x}

namespace Tilt
open Spectral

/-- The cone can be closer than the curvature scale but never
exceeds it by more than a constant factor. -/
theorem ceiling {M : Mat} (ht : Precision.Tide M) {k : ℝ} (hs : IsScale M k) :
    clearance M ≤ 2*k^2 := by
  have hQ : ‖Precision.invariant M‖ ≤ 3*(k^2)^2 := by
    obtain ⟨Z,rfl,hz⟩ := ht.entries
    obtain ⟨u,v,w,h⟩ := Spectral.split (Tides.I Z) (Tides.J Z)
    have hb (z : ℂ) (hr : Root (Tides.I Z) (Tides.J Z) z) : ‖z^2‖ ≤ (k^2)^2 := by
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply hs.largest z
      rwa [Eigen,characteristic _ hz]
    have he : Precision.invariant (Matrix.of Z.entry) = u^2+v^2+w^2 := by
      rw [Precision.invariant,(invariants Z hz).1,← h.pair]
      linear_combination -(u+v+w)*h.sum
    rw [he]
    have hu := hb u (h.roots.mpr (.inl rfl))
    have hv := hb v (h.roots.mpr (.inr (.inl rfl)))
    have hw := hb w (h.roots.mpr (.inr (.inr rfl)))
    linarith only [hu,hv,hw,norm_add_le (u^2) (v^2),norm_add_le (u^2+v^2) (w^2)]
  rcases (Precision.pos M).eq_or_lt with h|h
  · apply (clearance_le M).trans
    rw [Optics.weight,← h,sqrt_zero]
    positivity
  have hr := (Precision.bounds h).2.2.1.trans ((div_le_one h).mpr (Precision.shadow M))
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  apply (clearance_mass M).1.trans
  apply (mul_le_of_le_one_left (norm_nonneg _) hr).trans
  nlinarith only [hQ,sq_nonneg (k^2)]

end Tilt

namespace Actual
variable (p : Actual g b)
include p

/-- The clock works on an entire ball. Since its root ratio is above
one, that ball cannot meet tr(N²) = 0. -/
theorem clearance_bound :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      exp (2*b.area i-K*log (b.area i)) < clearance (f.weyl g τ) := by
  obtain ⟨K,hk,h⟩ := p.sample_clock 0 one_pos
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with i hi f τ ht
  obtain ⟨N,_,hn,he,_⟩ := nearest (f.weyl g τ)
  apply lt_of_not_ge
  intro he'
  have hs := shape_regular N (hi f τ ht N (he.trans_le he')).1.1.range.1
  apply hs
  rw [Precision.invariant] at hn
  simp [special,hn]

theorem clearance_ceiling {i : ℕ} (f : Axes b) {τ : ℝ} (ht : τ ∈ Icc (b.lead i) (b.beat i)) :
    clearance (f.weyl g τ) ≤
      2*exp (Cutoff.coefficient C*b.area i*log (b.area i)^3)^2 := by
  obtain ⟨hf,he⟩ := b.between ht
  have hu := b.dated hf
  have ha := active (b.within_arc hf)
  have hm := b.a.o.T_le ha hf.2
  have hp := zero_lt_one.trans_le (Duration.log_ge_one b.track.tail ha)
  have hh := (show (0:ℝ)<2 by norm_num).trans_le (b.track.tail.large _ ha).1
  obtain ⟨hk,_,_,h⟩ := b.track.sample ha
  have h' : Cutoff.K b.a.o b.θ (b.parameter τ) ≤
      exp (Cutoff.coefficient C*b.area i*log (b.area i)^3) := by
    rw [← log_le_iff_le_exp hk]
    apply h.trans
    unfold Logbook.area
    have hx := hh.trans_le hm
    have := Cutoff.coefficient_pos C
    gcongr
  rw [← he]
  refine (Tilt.ceiling (by rw [f.at_age g hu]; exact p.tide f hu) (p.spectral f hu)).trans ?_
  gcongr

end Actual

end
end Tidal.Letter
