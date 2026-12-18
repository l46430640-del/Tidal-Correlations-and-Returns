import Tidal.Rest.Layer

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant
open Spectral
open scoped Matrix

/-! The boost tends to the identity, so each projector has
unit Frobenius norm up to the same exponentially small error. -/

variable {ι : Type} {s : Scale ι} {v : ι → Velocity} {m : ι → Mat}
  {f g u : ι → ℂ} {x y z : Z s.K}

def longitudinal (a b : ℝ) : Mat := !![⟨a,0⟩,⟨0,-b⟩,0; ⟨0,b⟩,⟨a,0⟩,0; 0,0,1]

theorem aligned {v : Velocity} (hv : v.unit) (hx : v.x = 0) (hy : v.y = 0) :
    Boost.matrix v = longitudinal v.G v.b := by
  have he := (Boost.identities hv).2.1
  simp only [hx,hy,zero_pow (by decide : 2 ≠ 0),add_zero,zero_add] at he
  ext i j : 1
  apply Complex.ext
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp [Boost.matrix,Boost.spatialPart,Boost.cross,hx,hy,longitudinal]
  linarith only [he]

namespace Slow
variable (p : Slow s v)
include p

theorem matrix : MRead s (fun i => Boost.matrix (v i)) 1 := by
  have hg := p.G
  have hb := p.b
  have hn := hb.neg
  rw [neg_zero] at hn
  have h0 := Read.zero s
  have h1 := Read.one s
  refine MRead.congr (m := fun i => longitudinal (v i).G (v i).b) ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> constructor <;>
      simp [longitudinal] <;> assumption
  filter_upwards [p.unit,p.x,p.y] with i hi hx hy using (aligned hi hx hy).symm

theorem weight {k : Fin 3} (h : MRead s m (axis k)) :
    Read s (fun i => Optics.weight (turn (v i) (m i))) 1 := by
  have hh := (p.matrix.mul h).mul p.matrix.transpose
  rw [one_mul,Matrix.transpose_one,mul_one] at hh
  apply hh.weight zero_le_one
  fin_cases k <;> simp [total,Optics.axis,Fin.sum_univ_succ]

theorem readings (h : MRead s m (diag x y z)) (hf : CRead s f x) (hg : CRead s g y)
    (hu : CRead s u z) (hs : Simple x y z) :
    Read s (fun i => Optics.weight (turn (v i) (pol (m i) (f i) (g i) (u i)))) 1 ∧
    Read s (fun i => Optics.weight (turn (v i) (pol (m i) (g i) (u i) (f i)))) 1 ∧
    Read s (fun i => Optics.weight (turn (v i) (pol (m i) (u i) (f i) (g i)))) 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := diagonal hs
  have hp := h.projector hf hg hu hs
  have hq := h.projector hg hu hf hs.rotate.rotate
  have hr := h.projector hu hf hg hs.rotate
  rw [h₁] at hp
  rw [h₂] at hq
  rw [h₃] at hr
  exact ⟨p.weight hp,p.weight hq,p.weight hr⟩

end Slow

end
end Tidal.Rest
