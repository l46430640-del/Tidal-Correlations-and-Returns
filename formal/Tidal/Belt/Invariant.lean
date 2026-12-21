import Tidal.Gauge.Power
import Tidal.Optics.Axes

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Belt
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux Residue Optics
open scoped Classical Filter
variable {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity} {t u C κ c : ℝ} {i : ℕ}

open Spectral
open scoped Matrix
variable {ι : Type} {s : Scale ι} {m : ι → Mat} {w : ι → Velocity} {f : ι → ℝ}
  {σ : s.K} {x y z : Z s.K}

/-- The difference of the powers is boost invariant, whereas the
normalization used to read the nonzero gap costs four powers of Γ. -/
theorem transfer {V : Velocity} {M : Mat} (hv : V.unit)
    (he : electric (attenuate V M) ≠ 0) (d : ℝ) :
    d*Optics.amp V^4*(magnetic M-electric M)/electric (attenuate V M) =
      d*(balance (Optics.turn V M)-1) := by
  have h₀ := Gauge.difference (Optics.turn V M)
  rw [Optics.turn,Gauge.transpose_product (Boost.orthogonal hv),← Gauge.difference] at h₀
  have h₁ : electric (attenuate V M) = Optics.amp V^4*electric (Optics.turn V M) := by
    have scale (a : ℝ) (N : Mat) : electric ((a:ℂ) • N) = a^2*electric N := by
      simp [Optics.electric,Finset.mul_sum,mul_pow]
    rw [attenuate,scale,← pow_mul]
  rw [h₁] at he ⊢
  have hh := right_ne_zero_of_mul he
  rw [show magnetic M-electric M = magnetic (Optics.turn V M)-electric (Optics.turn V M) by
    unfold Optics.turn; linarith only [h₀],balance]
  have ha : Optics.amp V ≠ 0 := by unfold Optics.amp; exact one_div_ne_zero hv.1.ne'
  field_simp

theorem fourth (p : Fast s w σ) (h : MRead s m (diag x y z)) (hne : x ≠ y)
    (hf : Read s (fun i => f i*Optics.amp (w i)^4) 0) :
    Read s (fun i => f i*(balance (Optics.turn (w i) (m i))-1)) 0 := by
  have hh := p.reduce h
  rw [sheet p.light] at hh
  have he := hh.electric
  rw [(components p.light _).1] at he
  have hp := (mul_pos two_pos (ns_pos.mpr (sub_ne_zero.mpr hne))).ne'
  have hd := (hf.mul (h.magnetic.sub h.electric)).div he hp
  rw [zero_mul,zero_div] at hd
  exact hd.congr ((p.timelike.and (he.nonzero hp)).mono fun _ hi => transfer hi.1 hi.2 _)

theorem physical_gap {r : ι → Polar} {n H P a b : s.K} {ℓ : ι → ℝ}
    (u : Sample s r n H 0 P a b) (p : Fast s w σ) (hl : ∀ᶠ i in s.u, 0 < ℓ i)
    (hm : MRead s (fun i => A (r i)) (diag x y z)) (hxy : x ≠ y)
    (hf : Read s (fun i => f i*Optics.amp (w i)^4) 0) :
    Read s (fun i => f i*(balance (Boost.rest (r i) (ℓ i) (w i))-1)) 0 := by
  have hu : Tides.unit a b ≠ 0 := ns_pos.mp (by rw [ns_eq]; exact u.unit_sq.symm ▸ one_pos)
  have he : Tides.unit a b • diag x y z =
      diag (Tides.unit a b*x) (Tides.unit a b*y) (Tides.unit a b*z) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [diag]
  have hh := hm.smul u.angle
  rw [he] at hh
  refine (fourth p hh ((mul_right_inj' hu).not.mpr hxy) hf).congr ?_
  filter_upwards [u.valid,hl] with i hi ht
  rw [balance_eq hi ht]

end
end Tidal.Belt
