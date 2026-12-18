import Tidal.Optics.Fast

open Set Filter Topology Real
namespace Tidal.Optics
noncomputable section
open Turn Tidal.Frame Tides Particle Spectral Residue
open scoped Matrix Classical

/-! Equivalence of the two tidal powers from a single nonzero
transverse gap. The scale of the physical tensor cancels exactly. -/

variable {ι : Type} {s : Scale ι}
  {m n : ι → Mat} {X Y : Three (Z s.K)}
  {f g u : ι → ℂ} {x y z : Z s.K}
variable {v : ι → Velocity} {σ : s.K}

theorem weight_scale (M : Mat) {a : ℝ} (ha : 0 ≤ a) :
    weight ((a:ℂ) • M) = a*weight M := by
  have he : power ((a:ℂ) • M) = a^2*power M := by
    simp only [power,Finset.mul_sum,Matrix.smul_apply,smul_eq_mul,map_mul,Complex.normSq_ofReal,sq]
  rw [weight,he,sqrt_mul (sq_nonneg _),sqrt_sq ha,weight]

def balance (M : Mat) := magnetic M / electric M

theorem balance_scale (M : Mat) {a : ℝ} (ha : a ≠ 0) :
    balance ((a:ℂ) • M) = balance M := by
  have he : electric ((a:ℂ) • M) = a^2*electric M := by
    simp [electric,Finset.mul_sum,mul_pow]
  have hm : magnetic ((a:ℂ) • M) = a^2*magnetic M := by
    simp [magnetic,Finset.mul_sum,mul_pow]
  rw [balance,hm,he,mul_div_mul_left _ _ (pow_ne_zero _ ha),balance]

def attenuate (v : Velocity) (M : Mat) := ((amp v^2:ℝ):ℂ) • turn v M

theorem Fast.reduce (p : Fast s v σ) (h : MRead s m X) :
    MRead s (fun i => attenuate (v i) (m i)) (plane σ * X * (plane σ)ᵀ) := by
  apply ((p.matrix.mul h).mul p.matrix.transpose).congr
  filter_upwards with i
  simp only [attenuate,turn,Matrix.smul_mul,Matrix.transpose_smul,Matrix.mul_smul,smul_smul,
    Complex.ofReal_mul,sq]

theorem Fast.power (p : Fast s v σ) (h : MRead s m (diag x y z)) (hne : x ≠ y) :
    Read s (fun i => balance (turn (v i) (m i))) 1 := by
  have hh := p.reduce h
  rw [sheet p.light] at hh
  have he := hh.electric
  have hm := hh.magnetic
  rw [(components p.light _).1] at he
  rw [(components p.light _).2] at hm
  have hp := (mul_pos two_pos (ns_pos.mpr (sub_ne_zero.mpr hne))).ne'
  have hb := hm.div he hp
  rw [div_self hp] at hb
  refine hb.congr (p.timelike.mono fun i hi => balance_scale (a := amp (v i)^2) _ ?_)
  have := hi.1
  unfold amp
  positivity

theorem Fast.weight (p : Fast s v σ) (h : MRead s m X) {a : s.K} (ha : 0 ≤ a)
    (he : total (plane σ * X * (plane σ)ᵀ) = a^2) :
    Read s (fun i => amp (v i)^2*Optics.weight (turn (v i) (m i))) a :=
  ((p.reduce h).weight ha he).congr (.of_forall fun _ => weight_scale _ (sq_nonneg _))

theorem balance_eq {r : Polar} (hr : r.valid) {ℓ : ℝ} (hl : 0 < ℓ) (v : Velocity) :
    balance (Boost.rest r ℓ v) = balance (turn v (Tides.phase r • A r)) := by
  have hc : factor r ℓ = (((4*ℓ^2)⁻¹:ℝ):ℂ)*Tides.phase r := by
    simp only [factor,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow]
    ring
  have he : physical r ℓ = factor r ℓ • A r := physical_eq hr ℓ
  rw [Boost.rest,he,hc,mul_smul,Matrix.mul_smul,Matrix.smul_mul,balance_scale _ (by positivity),turn]

end
end Tidal.Optics
