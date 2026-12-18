import Tidal.Spectrum.Radius

open Set Filter Topology Real
namespace Tidal.Spectral
noncomputable section
open Turn Tidal.Frame Residue Tides
open scoped Classical

/-! The cutoff uses the true spectrum of the Weyl matrix. It
is unchanged by similarity and does not require simple roots. -/

def Eigen (W : Mat) (z : ℂ) := Matrix.det (z • (1 : Mat)-W) = 0

structure IsScale (W : Mat) (b : ℝ) : Prop where
  nonnegative : 0 ≤ b
  attains : ∃ z, Eigen W z ∧ ‖z‖ = b^2
  largest : ∀ z, Eigen W z → ‖z‖ ≤ b^2

variable {W U V : Mat} {b c : ℝ} {r : Polar} {z a : ℂ}

theorem IsScale.unique (h : IsScale W b) (g : IsScale W c) : b = c := by
  obtain ⟨z,hz,he⟩ := h.attains
  obtain ⟨x,hx,hf⟩ := g.attains
  exact (sq_eq_sq₀ h.nonnegative g.nonnegative).mp
    (le_antisymm (he.ge.trans (g.largest z hz)) (hf.ge.trans (h.largest x hx)))

theorem similar (h : V*U = 1) (W : Mat) (z : ℂ) : Eigen (U*W*V) z ↔ Eigen W z := by
  have h' : U*V = 1 := mul_eq_one_comm.mp h
  have he : z • (1 : Mat)-U*W*V = U*(z • (1 : Mat)-W)*V := by
    rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,h']
  rw [Eigen,he,Matrix.det_mul_comm,← mul_assoc,h,one_mul,Eigen]

theorem IsScale.sim (g : IsScale W b) (h : V*U = 1) : IsScale (U*W*V) b := by
  obtain ⟨z,hz,he⟩ := g.attains
  exact ⟨g.nonnegative,⟨z,(similar h W z).mpr hz,he⟩,fun x hx =>
    g.largest x ((similar h W x).mp hx)⟩

theorem scaled (ha : a ≠ 0) : Eigen (a • W) (a*z) ↔ Eigen W z := by
  rw [Eigen,← smul_smul,← smul_sub,Matrix.det_smul,mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ ha)

def size (r : Polar) := radius (quad (data r)) (cubic (data r))
def inverse (r : Polar) (ℓ : ℝ) := √(size r)/(2*ℓ)
def factor (r : Polar) (ℓ : ℝ) := ((ℓ:ℂ)^2)⁻¹*(phase r/4)

theorem eigen_A (r : Polar) (z : ℂ) :
    Eigen (A r) z ↔ Root (quad (data r)) (cubic (data r)) z := by
  rw [Eigen,A,characteristic _ (trace _)]
  rfl

theorem factor_norm (hr : r.valid) (ℓ : ℝ) :
    ‖factor r ℓ‖ = 1/(2*ℓ)^2 := by
  rw [factor,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    norm_div,phase_norm hr,show ‖(4:ℂ)‖ = 4 by norm_num]
  ring

theorem factor_ne (hr : r.valid) (hl : 0 < b) : factor r b ≠ 0 := by
  rw [← norm_ne_zero_iff,factor_norm hr]
  positivity

theorem spectrum (hr : r.valid) (hl : 0 < b) :
    IsScale (physical r b) (inverse r b) := by
  rw [physical_eq hr]
  have ha := factor_ne hr hl
  have hm : (inverse r b)^2 = ‖factor r b‖ * size r := by
    rw [inverse,div_pow,sq_sqrt (show 0 ≤ size r from nonneg ..),factor_norm hr]
    ring
  refine ⟨by unfold inverse; positivity,?_,?_⟩
  · let u := biggest (quad (data r)) (cubic (data r))
    exact ⟨factor r b*u,(scaled ha).mpr ((eigen_A _ _).mpr (biggest_root ..)),
      (norm_mul ..).trans hm.symm⟩
  intro z hz
  let v := z/factor r b
  have he : factor r b*v = z := mul_div_cancel₀ _ ha
  rw [← he] at hz ⊢
  rw [hm,norm_mul]
  exact mul_le_mul_of_nonneg_left ((eigen_A _ _).mp ((scaled ha).mp hz)).le (norm_nonneg _)

end
end Tidal.Spectral
