import Tidal.Rest.Forecast
import Tidal.Symmetry.Rescale

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant
open Axis

/-! The test can be applied to contractions in an arbitrary
orthonormal triad and is covariant under a change of twist units. -/

theorem usable_iff (M : Mat) : usable M ↔ 0 < gain M := by
  refine ⟨gain_pos,fun hh => ?_⟩
  by_contra! he
  unfold usable at he
  simp only [gain,result,dif_neg he,lt_self_iff_false] at hh

theorem triad {e : Axis → Boost.Four} (g : Weaver.Metric) (p : Weaver.Point) (h : Gauge.Ortho e)
    {v : Velocity} (hv : v.unit) (ht : e O = v.atAxis) :
    gain (Gauge.measured g p e) = gain (Vacuum.reading g p v) ∧
    time (Gauge.measured g p e) = time (Vacuum.reading g p v) := by
  have hl : earlyCut (Gauge.measured g p e) = earlyCut (Vacuum.reading g p v) := by
    rw [earlyCut,earlyCut,(Gauge.observer g p h hv).1,(Gauge.coordinates h _).1]
  simp only [gain,time,forecast,estimate,prediction,hl,Gauge.projections g p h hv ht,
    Gauge.shapes g p h hv,and_self]

theorem scale {K : ℝ} (hk : 0 < K) (M : Mat) :
    gain ((K:ℂ)^2 • M) = gain M ∧ time ((K:ℂ)^2 • M) = time M/K := by
  have ha : (K:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk.ne')
  have he : ‖(K:ℂ)^2‖ = K^2 := by simp [norm_pow,Real.norm_eq_abs]
  have hs (low : Bool) : estimate ((K:ℂ)^2 • M) low = estimate M low/K := by
    simp only [estimate,Instant.shape,Instant.U,Tides.units ha,Symmetry.spectrum ha,he,unitTime]
    rw [mul_assoc,mul_comm (K^2),div_mul_eq_div_div,Real.sqrt_div' _ (sq_nonneg _),
      sqrt_sq hk.le,div_mul_eq_mul_div]
  have hl : earlyCut ((K:ℂ)^2 • M) = earlyCut M := by rw [earlyCut,earlyCut,Tides.units ha]
  simp only [gain,time,forecast,hs,Symmetry.clock hk M (earlyCut M),hl,Symmetry.spectrum ha]
  split <;> exact ⟨trivial,rfl⟩

variable {ι : Type} {l : Filter ι} {T a b : ι → ℝ} {W U : ι → Mat} {fast : Prop}

theorem Forecast.congr (h : Forecast l T W a b fast)
    (he : ∀ᶠ i in l, gain (U i) = gain (W i) ∧ time (U i) = time (W i)) :
    Forecast l T U a b fast := by
  refine ⟨?_,h.inverse.congr ?_,h.future.congr ?_,h.next.congr ?_⟩
  · filter_upwards [he,h.regular] with i hi hr
    rwa [usable_iff,hi.1,← usable_iff]
  all_goals
    filter_upwards [he] with i hi
    simp only [hi.1,hi.2]

theorem Forecast.twist {K : ℝ} (h : Forecast l T W a b fast) (hk : 0 < K) :
    Forecast l T (fun i => (K:ℂ)^2 • W i) (fun i => a i/K) (fun i => b i/K) fast := by
  refine ⟨?_,h.inverse.congr ?_,h.future.congr ?_,h.next.congr ?_⟩
  · filter_upwards [h.regular] with i hi
    rwa [usable_iff,(scale hk _).1,← usable_iff]
  all_goals exact .of_forall fun _ => by simp only [(scale hk _).1,(scale hk _).2,div_div_div_cancel_right₀ hk.ne']

end
end Tidal.Rest
