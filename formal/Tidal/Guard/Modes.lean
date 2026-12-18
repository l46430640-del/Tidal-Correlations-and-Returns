import Tidal.Guard.Scale

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical
open Tidal.Precision
open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b c d σ : s.K}
  {v : ι → Velocity} {ℓ : ι → ℝ} {low : Bool}

private theorem band {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {H P q k a b c d : R} (e : Sweep H P q k a b) (hq : q < 2)
    (hc : c = a ∧ d = b ∨ c = b ∧ d = a) : |d-c| < 3*b := by
  have hu : a = q^2*b := by rw [e.first,sq,mul_assoc,← e.second]; ring
  have hq' : a < 4*b := by
    rw [hu]
    exact mul_lt_mul_of_pos_right (by nlinarith [e.ordered]) e.positive
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [abs_lt] <;>
    constructor <;> linarith [e.positive,e.gaps.1,e.gaps.2]

theorem modes (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (hz : z ≠ 0) (hq : q < 2) (hc : c = a ∧ d = b ∨ c = b ∧ d = a)
    (he : (point H P h z).re = Pencil.center a b d) :
    ∃ x y z, Fits x y z ∧ MRead s (fun i => A (r i)) (diag x y z) := by
  obtain ⟨hs,hn,hh⟩ := positions m e hz hc
  have hp := common_pos e m.unit_sq
  have hh₁ := mul_pos hp e.positive
  have hd : d = a ∨ d = b := (hc.imp And.right And.right).symm
  have hu : c = a ∨ c = b := hc.imp And.left And.left
  have hl : b ≤ d := hd.elim (fun he => he.symm ▸ (e.gaps.1.trans e.gaps.2).le) Eq.ge
  have hl' : b ≤ c := hu.elim (fun he => he.symm ▸ (e.gaps.1.trans e.gaps.2).le) Eq.ge
  have hx : leading H P h z a b = -(side H P h z d+side H P h z c) := by
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [leading,add_comm]
  have hd' := mul_le_mul_of_nonneg_left hl hp.le
  have hw' := mul_le_mul_of_nonneg_left hl' hp.le
  have h₀ : ns (Pencil.pair (side H P h z d) (side H P h z c)) <
      (3 * (common H P h z * b))^2 := by
    have ht := band e hq hc
    have ha : Pencil.pair (side H P h z d) (side H P h z c) =
        Pencil.pair (side H P h z b) (side H P h z a) := by
      rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Pencil.pair <;> ring
    rw [ha,(lengths e m.unit_sq hc he).1]
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    exact (mul_lt_mul_of_pos_left ht hp).trans_eq (by ring)
  have hf := fit_pair hs hx hh₁ (by rw [Precision.third e m.unit_sq hd he]; exact hd')
    (by rw [leg e m.unit_sq hd]; exact hd') (by rw [leg e m.unit_sq hu]; exact hw') h₀
  rcases hn with hn|hn
  · exact ⟨_,_,_,hf.1,axes m e hn hh⟩
  exact ⟨_,_,_,hf.2,axes m e hn ((add_comm ..).trans hh)⟩

end
end Tidal.Guard
