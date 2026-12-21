import Tidal.Invariant.Uniform

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

open Weaver Geometry Replica
variable {s : Model} {r : Reference} {e : Axis → Boost.Four} {p : Point}

variable {ι : Type*} {l : Filter ι} {p : ι → Point} {S : Set Point}

theorem Growth.diverges (h : Growth s S) (ht : Tendsto (fun i => (p i).1) l atTop)
    (hp : ∀ᶠ i in l, p i ∈ S) :
    Tendsto (fun i => Model.R (p i)^6*‖s.scalar (p i)‖) l atTop := by
  obtain ⟨c,hc,hh⟩ := h
  refine tendsto_atTop_mono' l ?_ (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht).const_mul_atTop hc)
  filter_upwards [ht.eventually hh,hp] with i hi hi' using hi (p i).2 hi'

theorem Growth.blowup (h : Growth s S) (ht : Tendsto (fun i => (p i).1) l atTop)
    (hp : ∀ᶠ i in l, p i ∈ S) :
    Tendsto (fun i => ‖s.scalar (p i)‖) l atTop := by
  refine tendsto_atTop_mono' l ?_ (h.diverges ht hp)
  filter_upwards [ht.eventually (eventually_ge_atTop 0)] with i hi
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hi)))

theorem Growth.no_limit [l.NeBot] (h : Growth s S)
    (ht : Tendsto (fun i => (p i).1) l atTop) (hp : ∀ᶠ i in l, p i ∈ S)
    (z : ℂ) : ¬ Tendsto (s.scalar ∘ p) l (𝓝 z) := by
  intro hz
  exact not_tendsto_nhds_of_tendsto_atTop (h.blowup ht hp) _ hz.norm

theorem Timed.diverges {J : Set ℝ} (h : Timed s J)
    (ht : Tendsto (fun i => (p i).1) l atTop) (hp : ∀ᶠ i in l, (p i).2 ∈ J) :
    Tendsto (fun i => reading s (p i).1 (p i).2/(p i).1^8) l atTop := by
  obtain ⟨c,hc,h⟩ := h
  apply tendsto_atTop_mono' l _ (tendsto_exp_atTop.comp ((tendsto_sqrt_atTop.comp ht).const_mul_atTop hc))
  filter_upwards [ht.eventually h,ht.eventually (eventually_gt_atTop 0),hp]
    with i hi ha hx
  exact (le_div_iff₀ (pow_pos ha 8)).mpr (hi _ hx)

end
end Tidal.Invariant
