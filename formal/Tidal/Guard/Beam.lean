import Tidal.Guard.Geometry

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical
open Tidal.Precision

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data

variable {ι : Type} {s : Scale ι} {X Y Z' : Z s.K} {σ : s.K}
  {v : ι → Velocity} {M : ι → Mat}

/-- Both powers of the measured matrix carry the very same boost. -/
theorem power_limit (p : Fast s v σ) (h : MRead s M (diag X Y Z')) :
    Read s (fun i => power (attenuate (v i) (M i))) (4*ns (X-Y)) := by
  have hh := (p.reduce h).power
  rwa [sheet p.light,total_wave p.light] at hh

theorem mul_diag (X Y Z' U V W : Z s.K) :
    diag X Y Z' * diag U V W = diag (X*U) (Y*V) (Z'*W) := by
  rw [diag,diag,diag,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem observe (h : MRead s M (diag X Y Z')) :
    Read s (fun i => ‖Matrix.trace (M i)‖^2) (ns (X+Y+Z')) := by
  have hh := (trace_read h).normSq
  simpa only [diag,Matrix.trace_diagonal,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,← add_assoc,
    Complex.normSq_eq_norm_sq] using hh

/-- The second estimate controls the cubic response even as the index diverges. -/
def Moments (M : Mat) :=
  Balanced M ∧ power (M^2)^3 ≤ 2 * power M^3 * ‖cubic M‖^2

theorem beam (p : Fast s v σ) (h : MRead s M (diag X Y Z')) (hx : Fits X Y Z') :
    ∀ᶠ i in s.u,
      power (attenuate (v i) (M i^2)) * ‖invariant (M i)‖^2 <
      4 * power (attenuate (v i) (M i)) * ‖cubic (M i)‖^2 ∧
      power (attenuate (v i) (M i^2))^3 <
      2 * power (attenuate (v i) (M i))^3 * ‖cubic (M i)‖^2 := by
  have h₂ := h.mul h
  rw [mul_diag] at h₂
  have h₃ := h₂.mul h
  rw [mul_diag] at h₃
  have h₁ := (power_limit p h₂).mul (observe h₂)
  have h₀ := ((Read.four s).mul (power_limit p h)).mul (observe h₃)
  have hr := ((power_limit p h₂).pow 3).lt
    (((Read.two s).mul ((power_limit p h).pow 3)).mul (observe h₃)) hx.sharp.2
  simpa only [Precision.invariant,cubic,pow_succ,pow_zero,one_mul] using
    (h₁.lt h₀ hx.sharp.1).and hr

private theorem squares (X Y Z : Z s.K) :
    total (diag X Y Z) = ns X+ns Y+ns Z := by
  simp [total,diag,Fin.sum_univ_succ,add_assoc]

theorem diagonal_bound (h : MRead s M (diag X Y Z')) (hx : Fits X Y Z') :
    ∀ᶠ i in s.u, Moments (M i) := by
  have h₂ := h.mul h
  rw [mul_diag] at h₂
  have h₃ := h₂.mul h
  rw [mul_diag] at h₃
  have h₁ := h₂.power.mul (observe h₂)
  have h₀ := ((Read.four s).mul h.power).mul (observe h₃)
  have hr := h₂.power.pow 3
  have hs := ((Read.two s).mul (h.power.pow 3)).mul (observe h₃)
  simp only [squares,map_mul] at h₁ h₀ hr hs
  have hh := hx.rest
  simp only [sq] at hh
  filter_upwards [h₁.lt h₀ hh.1,hr.lt hs hh.2] with i hi hi'
  simpa only [Moments,Balanced,Precision.invariant,cubic,pow_succ,pow_zero,one_mul] using
    And.intro hi.le hi'.le

end
end Tidal.Guard
