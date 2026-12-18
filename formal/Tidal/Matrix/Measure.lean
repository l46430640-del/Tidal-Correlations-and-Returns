import Tidal.Matrix.Polynomial

open Set Filter Topology Real
namespace Tidal.Tides
noncomputable section
open Turn Tidal.Frame Residue Pencil
open scoped Classical

/-! Measurement along any differentiable curve in the quotient,
including curves whose speed is arbitrarily close to light speed. -/

def omega (r : Polar) (v : ℝ) := r.P*r.ζ+r.bend*v

def jet (r : Polar) (v : ℝ) : Input (D₁ ℂ) :=
  ⟨⟨r.n,r.flow.n⟩,⟨r.H,r.flow.H⟩,⟨r.D,r.flow.D⟩,⟨r.P,r.flow.P⟩,
   ⟨r.J,r.flow.J⟩,⟨r.C,r.flow.C⟩,⟨phase r,-Complex.I*(omega r v:ℂ)*phase r⟩⟩

def S (r : Polar) := index (quad (data r)) (cubic (data r))

def velocity (r : Polar) (v : ℝ) :=
  rate (quad (data r)) (cubic (data r)) (quad (jet r v)).im (cubic (jet r v)).im

variable {o : Orbit} {t : ℝ} {θ : ℝ → ℝ} {v : ℝ}

theorem angle_deriv (ht : o.a ≤ t) (hθ : HasDerivAt θ (o.R t*v) t) :
    let r := pose o t (θ t)
    HasDerivAt (fun u => (pose o u (θ u)).h) (omega r v*r.ζ) t ∧
    HasDerivAt (fun u => (pose o u (θ u)).ζ) (-(omega r v)*r.h) t := by
  dsimp only
  rw [omega,bend_eq]
  constructor
  · convert! dtilt (o.flow t ht).hs hθ using 1
    simp only [pose]
    ring
  convert! dspin (o.flow t ht).hs hθ using 1
  simp only [pose]
  ring

theorem phase_deriv (ht : o.a ≤ t) (hθ : HasDerivAt θ (o.R t*v) t) :
    let r := pose o t (θ t)
    HasDerivAt (fun u => phase (pose o u (θ u))) (-Complex.I*(omega r v:ℂ)*phase r) t := by
  obtain ⟨hd,hg⟩ := angle_deriv ht hθ
  convert! hd.ofReal_comp.add (hg.ofReal_comp.mul_const Complex.I) using 1
  · funext u; apply Complex.ext <;> simp [phase]
  apply Complex.ext <;> simp [phase]

theorem track (ht : o.a ≤ t) (hθ : HasDerivAt θ (o.R t*v) t) :
    Match (Tracks t) (fun u => data (pose o u (θ u))) (jet (pose o t (θ t)) v) := by
  have he := temporal ht (θ t)
  exact ⟨⟨rfl,he.n.ofReal_comp⟩,⟨rfl,he.H.ofReal_comp⟩,⟨rfl,he.D.ofReal_comp⟩,
    ⟨rfl,he.P.ofReal_comp⟩,⟨rfl,he.J.ofReal_comp⟩,⟨rfl,he.C.ofReal_comp⟩,⟨rfl,phase_deriv ht hθ⟩⟩

theorem dindex {f g : ℝ → ℂ} {x y : ℂ} (hf : HasDerivAt f x t)
    (hg : HasDerivAt g y t) (hn : f t ≠ 0) :
    HasDerivAt (fun u => index (f u) (g u)) (rate (f t) (g t) x y) t := by
  convert! ((hg.pow 2).const_mul (27:ℂ)).div ((hf.pow 3).const_mul (4:ℂ)) (by simp [hn]) using 1
  simp [rate]
  field_simp

theorem dS (ht : o.a ≤ t) (hθ : HasDerivAt θ (o.R t*v) t)
    (hi : quad (data (pose o t (θ t))) ≠ 0) :
    HasDerivAt (fun u => S (pose o u (θ u))) (velocity (pose o t (θ t)) v) t := by
  obtain ⟨hf,hg⟩ := (track_rules t).both (track ht hθ)
  exact dindex hf.velocity hg.velocity hi

theorem imag_deriv {f : ℝ → ℂ} {z : ℂ} (h : HasDerivAt f z t) :
    HasDerivAt (fun u => (f u).im) z.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

theorem real_deriv {f : ℝ → ℂ} {z : ℂ} (h : HasDerivAt f z t) :
    HasDerivAt (fun u => (f u).re) z.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

end
end Tidal.Tides
