import Tidal.Principal.Norm

open Set Filter Topology Real
namespace Tidal.Principal
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Optics
open scoped Matrix Classical

open Boost
variable {E F M R : Mat} {x y z : ℂ} {v : Velocity}

theorem invariant (hr : Gauge.Rotation R) (E : Mat) : observer (R * E) = observer E := by
  have he : gram (R*E) = gram E := by
    rw [gram,Matrix.conjTranspose_mul,hr.real,← Matrix.mul_assoc,Matrix.mul_assoc Eᴴ,
      hr.ortho,Matrix.mul_one,gram]
  have hp : power (R*E) = power E := by
    apply Complex.ofReal_injective
    rw [← trace_power,← trace_power]
    exact congrArg Matrix.trace he
  simp [observer,he,lorentz,hp]

theorem reverse (hr : Gauge.Rotation R) : Gauge.Rotation Rᵀ := by
  constructor
  · rw [Matrix.transpose_transpose,mul_eq_one_comm.mp hr.ortho]
  rw [Matrix.transpose_conjTranspose,← Matrix.conjTranspose_transpose,hr.real]

private theorem real_signs (ho : Rᵀ*R = 1)
    (h : R = Matrix.diagonal (fun i => R i i)) : Gauge.Rotation R := by
  refine ⟨ho,?_⟩
  rw [h,Matrix.diagonal_transpose]
  rw [h,Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal] at ho
  ext i j
  by_cases hij : i = j
  · subst j
    have hf := congrArg (fun m => m i i) ho
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,← sq,sq_eq_one_iff] at hf
    rcases hf with hi|hi <;> simp [hi]
  simp [hij,Ne.symm hij]

/-- Normalized eigenframes for a fixed ordering differ only by real column signs. -/
theorem signs (hs : Simple x y z) (he : Eᵀ*E = 1) (hf : Fᵀ*F = 1)
    (hd : E*diag x y z*Eᵀ = F*diag x y z*Fᵀ) : Gauge.Rotation (Eᵀ*F) := by
  apply real_signs
  · rw [Matrix.transpose_mul,Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc Fᵀ,mul_eq_one_comm.mp he,Matrix.mul_one,hf]
  apply rigid (distinct hs)
  have hc := congrArg (fun m => Eᵀ * m * F) hd
  simp only [Matrix.mul_assoc, hf, Matrix.mul_one] at hc
  rw [← Matrix.mul_assoc Eᵀ E,he,Matrix.one_mul,← Matrix.mul_assoc Eᵀ F] at hc
  exact hc.symm

/-- The boost from the measuring axes to a principal frame. -/
def PrincipalRest (M : Mat) (x y z : ℂ) (v : Velocity) : Prop :=
  v.unit ∧ ∃ R : Mat, Gauge.Rotation R ∧
    matrix v * M * (matrix v)ᵀ = R * diag x y z * Rᵀ

theorem exists_rest (he : Eᵀ*E = 1) (hd : M = E * diag x y z * Eᵀ) :
    PrincipalRest M x y z (observer Eᵀ) := by
  have ht : Eᵀᵀ * Eᵀ = 1 := by rw [Matrix.transpose_transpose,mul_eq_one_comm.mp he]
  obtain ⟨R,hr,hf⟩ := decomposition ht
  refine ⟨unit ht,Rᵀ,reverse hr,?_⟩
  let P := matrix (observer Eᵀ)
  have hp : P * Pᵀ = 1 := mul_eq_one_comm.mp (Boost.orthogonal (unit ht))
  have hg : P * E = Rᵀ := by
    have hn := congrArg Matrix.transpose hf
    rw [Matrix.transpose_transpose,Matrix.transpose_mul] at hn
    conv => lhs; rhs; rw [hn]
    change P * (Pᵀ * Rᵀ) = _
    rw [← Matrix.mul_assoc,hp,Matrix.one_mul]
  rw [hd,← hg,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc,P]

theorem unique (hs : Simple x y z) (he : Eᵀ*E = 1) (hd : M = E * diag x y z * Eᵀ)
    (p : PrincipalRest M x y z v) : v = observer Eᵀ := by
  obtain ⟨hv,R,hr,ha⟩ := p
  let P := matrix v * E
  have hp : Pᵀ * P = 1 := by
    unfold P
    rw [Matrix.transpose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc Eᵀ,Boost.orthogonal hv,Matrix.mul_one,he]
  have hf : P * diag x y z * Pᵀ = R * diag x y z * Rᵀ := by
    rw [← ha,hd]
    unfold P
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hq := signs hs hp hr.ortho hf
  have ht : (Pᵀ * R) * (Rᵀ * matrix v) = Eᵀ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc Pᵀ,mul_eq_one_comm.mp hr.ortho,Matrix.mul_one]
    unfold P
    rw [Matrix.transpose_mul,Matrix.mul_assoc,Boost.orthogonal hv,Matrix.mul_one]
  exact (recover hv).symm.trans <| ((invariant (reverse hr) _).symm.trans <|
    (invariant hq _).symm.trans (congrArg observer ht))

theorem principal (hm : Mᵀ = M) {low : Bool} (hs : Optics.Star M x y z low) :
    (∃! v, PrincipalRest M x y z v) ∧
    ∀ v, PrincipalRest M x y z v → (result M low).G = v.G^2 := by
  obtain ⟨E,he,hd⟩ := basis hm hs.spectrum hs.simple
  refine ⟨⟨_,exists_rest he hd,fun _ => unique hs.simple he hd⟩,fun v hv => ?_⟩
  rw [unique hs.simple he hd hv,reverse_gain]
  exact (read he hs hd).1

end
end Tidal.Principal
