import Tidal.Cost.Trace

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data Flux

variable {ι : Type} {l : Filter ι} {s : Scale ι} {b : Train}
  {t : ι → ℝ} {j : ι → ℕ} {C δ : ℝ} {p : ℝ → Plane} {a : Mark}

theorem clearance_mass (M : Mat) :
    clearance M ^ 2 ≤ Precision.radius M * ‖Precision.invariant M‖ ∧
      Precision.radius M * ‖Precision.invariant M‖ ≤ 2 * clearance M ^ 2 := by
  rw [clearance,mul_pow,Precision.square]
  rcases (Precision.pos M).eq_or_lt with h|h
  · have he := (norm_nonneg _).antisymm' ((Precision.shadow M).trans h.ge)
    rw [← h,he,mul_zero,mul_zero,mul_zero]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨hd,h₁,h₂,_⟩ := Precision.bounds h
  rw [Precision.contrast,div_le_iff₀ (by norm_num),div_le_iff₀ h] at h₁
  rw [Precision.contrast,le_div_iff₀ h] at h₂
  constructor
  · linear_combination Precision.radius M * h₂
  linear_combination Precision.radius M * h₁

theorem absolute (g : Series b p C δ l j t) (w : Traveller b.o a p C) :
    ∃ K > 0, ∀ᶠ i in l, let D := clearance (imageAt b a p (t i))
      0 < D ∧ |log D - 2*b.o.T (t i)| ≤ K*log (b.o.T (t i)) := by
  let M i := imageAt b a p (t i)
  have hr : ∃ K > 0, ∀ᶠ i in l,
      0 < clearance (M i)^2 * b.o.R (t i)^4 ∧
      |log (clearance (M i)^2 * b.o.R (t i)^4)| ≤ K*log (b.o.T (t i)) := by
    apply polynomial g
    intro s hu r
    obtain ⟨y,hy,h⟩ := read_product w r (g.event.filter_mono hu)
    obtain ⟨x,hx⟩ := bounded h (f := fun i => clearance (M i)^2 * b.o.R (t i)^4)
      (.of_forall fun i => by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (clearance_mass _).1 (by positivity))
    have he : y ≤ 2*x := h.le ((Read.two s).mul hx) (.of_forall fun i => by
      rw [← mul_assoc 2]
      exact mul_le_mul_of_nonneg_right (clearance_mass _).2 (by positivity))
    exact ⟨x,pos_of_mul_pos_right (hy.trans_le he) two_pos.le,hx⟩
  obtain ⟨K,hK,h⟩ := hr
  refine ⟨K/2,by positivity,?_⟩
  filter_upwards [h,g.arc] with i hi ha
  have hp := b.o.rpos (active ha)
  have hd := lt_of_le_of_ne (clearance_nonneg (M i)) (by
    intro hh
    exact hi.1.ne (by rw [← hh]; ring))
  have he := hi.2
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at he
  push_cast at he
  refine ⟨hd,?_⟩
  change |log (clearance (M i)) - 2*b.o.T (t i)| ≤ _
  unfold Orbit.T at he ⊢
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2]

end
end Tidal.Cost
