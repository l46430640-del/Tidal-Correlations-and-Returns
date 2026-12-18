import Tidal.Cost.Perpendicular

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data Flux

open Precision

variable {M D : Mat}

theorem saturated_point (ha : ‖Precision.invariant M‖ = power M)
    (hd : Dᴴ = D) (hp : 0 < power D) (hh : Matrix.trace (M*D) = 0) :
    ∃ c : ℂ, let V := (1/2:ℂ) • (M - c • D)
      Precision.invariant V = 0 ∧ power (M-V) = (power M - slack M)/2 := by
  have he : Matrix.trace (Mᴴ*D) = 0 := by
    rw [Matrix.trace_mul_comm,← hd,← Matrix.conjTranspose_mul,Matrix.trace_conjTranspose,
      hh,star_zero]
  have ht : Precision.invariant D = ↑(power D) := by
    rw [Precision.invariant,sq,← trace_power,hd]
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-Precision.invariant M/↑(power D)) two_pos
  have hu := congrArg norm hc
  rw [norm_pow,norm_div,norm_neg,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hu
  have hx := (eq_div_iff hp.ne').mp hu
  refine ⟨c,?_⟩
  dsimp only
  constructor
  · rw [invariant_smul,invariant_sub,invariant_smul,ht,hc,Matrix.mul_smul,Matrix.trace_smul,
      hh,smul_zero,mul_zero,sub_zero,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),
      add_neg_cancel,mul_zero]
  have hr : M - (1/2:ℂ) • (M - c • D) = (1/2:ℂ) • (M - (-c) • D) := by module
  have hs : slack M = 0 := by unfold slack; rw [ha,sub_self,sqrt_zero]
  rw [hr,power_smul,power_sub,power_smul,norm_neg,hx,Matrix.mul_smul,
    Matrix.trace_smul,he,smul_zero,Complex.zero_re,hs,norm_div,norm_one,Complex.norm_ofNat]
  ring

theorem witness (M : Mat) : ∃ V : Mat, (Tide M → Tide V) ∧
    Precision.invariant V = 0 ∧ power (M-V) = (power M - slack M)/2 := by
  rcases (Precision.shadow M).eq_or_lt with h|h
  · obtain ⟨D,hD,hd,hp,hh⟩ := tangent M
    obtain ⟨c,h₀,hc⟩ := saturated_point h hd hp hh
    exact ⟨_,fun p => (p.sub (hD.scale c)).scale _,h₀,hc⟩
  obtain ⟨V,t,hp,h₀,ht,_,hd⟩ := Precision.project h
  exact ⟨V,hp,h₀,Precision.distance h₀ ht hd⟩

/-- A genuine distance even for a corrupted matrix with no symmetry
or normalization. An admissible matrix always has an admissible minimizer. -/
theorem nearest (M : Mat) : ∃ V : Mat, (Tide M → Tide V) ∧ Precision.invariant V = 0 ∧
    weight (M-V) = clearance M ∧ ∀ N : Mat, Precision.invariant N = 0 →
      clearance M ≤ weight (M-N) := by
  obtain ⟨V,hp,h₀,hd⟩ := witness M
  refine ⟨V,hp,h₀,?_,?_⟩
  · exact (sq_eq_sq₀ (sqrt_nonneg _) (clearance_nonneg M)).mp
      ((Precision.square _).trans (hd.trans (clearance_sq M).symm))
  intro N hn
  have hh := (clearance_mass N).1
  rw [hn,norm_zero,mul_zero] at hh
  have he := sq_eq_zero_iff.mp (hh.antisymm (sq_nonneg _))
  have hl := lipschitz M N
  rwa [he,sub_zero,abs_of_nonneg (clearance_nonneg _)] at hl

end
end Tidal.Cost
