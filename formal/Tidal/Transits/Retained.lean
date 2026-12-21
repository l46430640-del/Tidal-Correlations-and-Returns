import Tidal.Transits.Gauss

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open BianchiIX
variable {E : Set ℝ} {F : ℝ → ℝ} {R L : ℕ → ℝ} {J : ℕ → ℕ}
  {V : ℝ → Particle.Velocity}

theorem selected (hc : Timing.Chain a x J C) (ha : Controlled a C)
    (hr : Latitude.Accurate a R) :
    ∀ᶠ i in atTop, (R i < 2 ↔ i ∈ range J) ∧
      (R i^2 < 2 ↔ ∃ k, i = J k ∧ gaussMap^[k] x < √2-1) := by
  filter_upwards [Summits.test ha hr] with i hi
  rw [hi.2.2.1,hi.2.2.2]
  have hs : 1/2 < a.r i ↔ i ∈ range J := by
    constructor
    · intro h
      obtain ⟨k,rfl⟩ := Pulse.marked hc h
      exact mem_range_self k
    rintro ⟨k,rfl⟩
    exact hc.right k
  refine ⟨hs,?_⟩
  constructor
  · intro h
    have ht : 1/2 < Flux.cutLevel := by
      rw [Flux.cutLevel,div_lt_div_iff₀ (by norm_num : (0:ℝ)<2) (by positivity)]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
    obtain ⟨k,rfl⟩ := hs.mp (ht.trans h)
    exact ⟨k,rfl,(hc.bits k).mp h⟩
  rintro ⟨k,rfl,hk⟩
  exact (hc.bits k).mpr hk

theorem follows (hc : Timing.Chain a x J C) (hr : Latitude.Accurate a R) :
    Ranks.Follows x (fun k => R (J k)-1) := by
  apply (hr.limit.comp hc.increasing.tendsto_atTop).congr
  intro k
  rw [Function.comp_apply,hc.rank]; ring

theorem Stream.retained (s : Stream a R E F) (hc : Timing.Chain a x J C)
    (ha : Controlled a C) :
    Latitude.Lists a R (fun i => i ∈ range J) (samples E F (Iio 2)) := by
  refine ⟨s.inside,?_⟩
  filter_upwards [(s.lists (Iio 2)).enumerates,selected hc ha s.precise.accurate]
    with i hi hs
  exact ⟨fun h => hi.1 (hs.1.mpr h),fun _ ht => (hi.2 _ ht).trans (and_congr_left'
    hs.1)⟩

theorem Stream.series (s : Stream a R E F) (hc : Timing.Chain a x J C)
    (hx : Generic.Standard x) : Gauss (fun k => F (R (J k))-1) :=
  blocks hx (follows hc s.precise.accurate)

end
end Tidal.Transits
