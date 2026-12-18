import Tidal.Dial.Radii

open Real
namespace Tidal.Guard
open Tides Spectral Optics Precision
open scoped Matrix Matrix.Norms.Frobenius

/-! Transport along a complex orthogonal orbit. For fixed simple
spectrum, the norm of the boost need grow at most linearly with
the Frobenius norm of the target. -/

private theorem roots {W : Mat} (h : Tide W) (x : ℂ) :
    Eigen W x ↔ Root (Dial.I W) (Dial.J W) x := by
  obtain ⟨m,rfl,ht⟩ := h.entries
  rw [Eigen,characteristic m ht,Root,Dial.I,Dial.J,(invariants m ht).1,(invariants m ht).2]
  simp

private theorem pole (x y z : ℂ) :
    ∃ C > 0, ∀ V : Mat, weight (pol V x y z) ≤ C*(1+weight V)^2 := by
  let d := ((x-y)*(x-z))⁻¹
  let l (u : ℂ) := 1+‖u • (1 : Mat)‖
  refine ⟨(1+‖d‖)*l y*l z,by unfold l; positivity,fun V => ?_⟩
  have hb (u : ℂ) : weight (V-u • 1) ≤ l u*(1+weight V) := by
    simp only [l,Precision.frobenius]
    apply (norm_sub_le _ _).trans
    nlinarith [norm_nonneg V,norm_nonneg (u • (1 : Mat))]
  rw [pol,Precision.frobenius,norm_smul,← Precision.frobenius]
  have hv (M : Mat) : 0 ≤ weight M := sqrt_nonneg _
  calc
    _ ≤ (1+‖d‖)*(weight (V-y • 1)*weight (V-z • 1)) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) (product _ _) (hv _) (by positivity)
    _ ≤ (1+‖d‖)*(l y*(1+weight V)*(l z*(1+weight V))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hb y) (hb z) (hv _) ((hv _).trans (hb y))) (by positivity)
    _ = _ := by ring

/-- The two trace invariants determine the orbit off the Kasner segment.
The constant is independent of the target on that orbit. -/
theorem transport {W : Mat} (h : Tide W) (he : Outside (special W)) :
    ∃ K > 0, ∀ V, Tide V → Dial.I V = Dial.I W → Dial.J V = Dial.J W →
      ∃ v : Particle.Velocity, v.unit ∧ v.G^2 ≤ K*(1+weight V)^2 ∧
        ∃ R, Gauge.Rotation R ∧ turn v W = R*V*Rᵀ := by
  obtain ⟨x,y,z,H⟩ := h.simple he
  obtain ⟨E,hE,hW⟩ := Principal.basis h.sym H.spectrum H.simple
  obtain ⟨a,ha,ha'⟩ := pole x y z
  obtain ⟨b,hb,hb'⟩ := pole y z x
  obtain ⟨c,hc,hc'⟩ := pole z x y
  have hp := pos Eᵀ
  refine ⟨1+(a+b+c)*power Eᵀ,by positivity,fun V hv hi hj => ?_⟩
  have hs : Spectrum V x y z := by
    intro u
    rw [roots hv,hi,hj,← roots h,H.spectrum]
  obtain ⟨F,hF,hV⟩ := Principal.basis hv.sym hs H.simple
  have ho : (F*Eᵀ)ᵀ*(F*Eᵀ) = 1 := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc E,
      hF,Matrix.mul_one,mul_eq_one_comm.mp hE]
  obtain ⟨R,hR,hr⟩ := Principal.decomposition ho
  refine ⟨_,Principal.unit ho,?_,Rᵀ,Principal.reverse hR,?_⟩
  · have hg := (Principal.gain_eq hF H.simple hV).trans (Principal.square F).2
    unfold gain at hg
    have hf : power F ≤ (a+b+c)*(1+weight V)^2 := by
      linarith only [hg,ha' V,hb' V,hc' V]
    have hm := pow_le_pow_left₀ (show 0 ≤ weight (F*Eᵀ) from sqrt_nonneg _) (product F Eᵀ) 2
    rw [mul_pow,square,square,square] at hm
    rw [(Principal.square _).2]
    have hl : 1 ≤ (1+weight V)^2 := one_le_pow₀ (le_add_of_nonneg_right (sqrt_nonneg _))
    have hu := hm.trans (mul_le_mul_of_nonneg_right hf hp)
    linarith only [hl,hu,pos (F*Eᵀ)]
  have hr' := congrArg (Rᵀ * ·) hr
  rw [← Matrix.mul_assoc Rᵀ R,hR.ortho,one_mul] at hr'
  have hc : Boost.matrix (Principal.observer (F*Eᵀ)) * E = Rᵀ * F := by
    rw [← hr',Matrix.mul_assoc Rᵀ,Matrix.mul_assoc F,hE,Matrix.mul_one]
  rw [turn,hW,hV]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ E, hc]
  have he' := congrArg Matrix.transpose hc
  rw [Matrix.transpose_mul,Matrix.transpose_mul] at he'
  rw [he',Matrix.mul_assoc Rᵀ F]

end Tidal.Guard
