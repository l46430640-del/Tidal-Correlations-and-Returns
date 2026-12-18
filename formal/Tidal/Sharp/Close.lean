import Tidal.Sharp.Fast

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

/-- Polynomial propagation of errors. The two residues are left explicit
so that a later cancellation only needs to test one value. -/
structure Close {ι : Type} (s : Scale ι) (b : ι → ℝ) (F G : ι → ℂ) (z : Z s.K) : Prop where
  left : CRead s F z
  right : CRead s G z
  bound : CFast s b (fun i => F i-G i)

namespace Close
variable {ι : Type} {s : Scale ι} {b : ι → ℝ} {F G A B : ι → ℂ} {z w : Z s.K}

theorem refl (h : CRead s F z) (b : ι → ℝ) : Close s b F F z :=
  ⟨h,h,by simpa using CFast.zero s b⟩

theorem vanish (h : CRead s F 0) (hd : CFast s b F) : Close s b F (fun _ => 0) 0 :=
  ⟨h,CRead.zero _,by simpa using hd⟩

theorem congr (h : Close s b F G z) (hf : F =ᶠ[s.u] A) (hg : G =ᶠ[s.u] B) :
    Close s b A B z :=
  ⟨h.left.congr hf,h.right.congr hg,h.bound.congr
    ((hf.and hg).mono fun _ hi => by simp only [hi.1,hi.2])⟩

theorem add (h : Close s b F G z) (k : Close s b A B w) :
    Close s b (fun i => F i+A i) (fun i => G i+B i) (z+w) :=
  ⟨h.left.add k.left,h.right.add k.right,
    (h.bound.add k.bound).congr (.of_forall fun i => by ring)⟩

theorem sub (h : Close s b F G z) (k : Close s b A B w) :
    Close s b (fun i => F i-A i) (fun i => G i-B i) (z-w) :=
  ⟨h.left.sub k.left,h.right.sub k.right,
    (h.bound.sub k.bound).congr (.of_forall fun i => by ring)⟩

theorem mul (h : Close s b F G z) (k : Close s b A B w) :
    Close s b (fun i => F i*A i) (fun i => G i*B i) (z*w) :=
  ⟨h.left.mul k.left,h.right.mul k.right,
    ((h.bound.mul k.left).add (k.bound.mul h.right)).congr (.of_forall fun i => by ring)⟩

theorem pow (h : Close s b F G z) (n : ℕ) :
    Close s b (fun i => F i^n) (fun i => G i^n) (z^n) := by
  induction n with
  | zero => simpa using refl (CRead.one s) b
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem conj (h : Close s b F G z) :
    Close s b (fun i => star (F i)) (fun i => star (G i)) (star z) :=
  ⟨h.left.star,h.right.star,by simpa only [star_sub] using h.bound.star⟩

theorem norms (h : Close s b F G z) : Fast s b (fun i => ‖F i‖^2-‖G i‖^2) := by
  simpa only [Complex.star_def,Complex.mul_conj,Complex.sub_re,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using (h.mul h.conj).bound.re

end Close

end
end Tidal.Sharp
