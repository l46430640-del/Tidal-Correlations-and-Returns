import Tidal.Matrix.Cross

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Tidal.Frame Residue Tides
open scoped Classical

/-! Ordinary limits of the invariant and its derivative. The same
polynomial argument as for the asymptotic pencil applies here. -/

structure Limit {ι : Type} (l : Filter ι) (r : ι → Polar) (p : Polar) : Prop where
  n : Tendsto (fun i => (r i).n) l (𝓝 p.n)
  H : Tendsto (fun i => (r i).H) l (𝓝 p.H)
  D : Tendsto (fun i => (r i).D) l (𝓝 p.D)
  P : Tendsto (fun i => (r i).P) l (𝓝 p.P)
  J : Tendsto (fun i => (r i).J) l (𝓝 p.J)
  C : Tendsto (fun i => (r i).C) l (𝓝 p.C)
  h : Tendsto (fun i => (r i).h) l (𝓝 p.h)
  ζ : Tendsto (fun i => (r i).ζ) l (𝓝 p.ζ)

variable {ι : Type} {l : Filter ι} {r : ι → Polar} {p : Polar} {v : ι → ℝ} {w : ℝ}

structure DualLimit (l : Filter ι) (f : ι → D₁ ℂ) (z : D₁ ℂ) : Prop where
  val : Tendsto (fun i => (f i).re) l (𝓝 z.re)
  vel : Tendsto (fun i => (f i).im) l (𝓝 z.im)

theorem rules (l : Filter ι) : Rules (DualLimit l) := by
  constructor
  · exact fun hf hg => ⟨hf.val.add hg.val,hf.vel.add hg.vel⟩
  · exact fun hf hg => ⟨hf.val.sub hg.val,hf.vel.sub hg.vel⟩
  · intro f g x y hf hg
    constructor
    · simp only [QuadraticAlgebra.re_mul,zero_mul,add_zero]
      exact hf.val.mul hg.val
    simp only [QuadraticAlgebra.im_mul,zero_mul,add_zero]
    exact (hf.val.mul hg.vel).add (hf.vel.mul hg.val)
  · exact fun hf => ⟨hf.val.neg,hf.vel.neg⟩
  · exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  · exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩

namespace Limit
variable (e : Limit l r p) (hv : Tendsto v l (𝓝 w))
include e hv

theorem angular : Tendsto (fun i => omega (r i) (v i)) l (𝓝 (omega p w)) :=
  (e.P.mul e.ζ).add ((e.C.sub (e.h.mul e.J)).mul hv)

theorem inputs : Tides.Match (DualLimit l) (fun i => jet (r i) (v i)) (jet p w) := by
  have lift {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) :
      Tendsto (fun i => (f i : ℂ)) l (𝓝 (x : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp h
  have ha : Tendsto (fun i => Tides.phase (r i)) l (𝓝 (Tides.phase p)) := by
    have hf (p : Polar) : Tides.phase p = (p.h : ℂ) + (p.ζ : ℂ)*Complex.I := by
      apply Complex.ext <;> simp [Tides.phase]
    simp only [hf]
    exact (lift e.h).add ((lift e.ζ).mul_const Complex.I)
  exact ⟨⟨lift e.n,lift ((e.D.pow 2).neg.div_const 2)⟩,
    ⟨lift e.H,lift ((e.J.pow 2).neg.div_const 2)⟩,
    ⟨lift e.D,lift (e.D.mul ((e.n.const_mul 2).sub e.H))⟩,
    ⟨lift e.P,lift (e.J.neg.mul e.C)⟩,⟨lift e.J,lift ((e.P.mul e.C).sub (e.n.mul e.J))⟩,
    ⟨lift e.C,lift ((e.P.mul e.J).sub (e.n.mul e.C))⟩,
    ⟨ha,((lift (e.angular hv)).const_mul (-Complex.I)).mul ha⟩⟩

theorem invariants (hn : quad (data p) ≠ 0) :
    (∀ᶠ i in l, quad (data (r i)) ≠ 0) ∧
    Tendsto (fun i => S (r i)) l (𝓝 (S p)) ∧
    Tendsto (fun i => slope (r i) (v i)) l (𝓝 (slope p w)) := by
  obtain ⟨a,b⟩ := (rules l).both (e.inputs hv)
  have h := a.val
  have g := b.val
  simp only [quad_val,cubic_val] at h g
  have d : Tendsto (fun i => velocity (r i) (v i)) l (𝓝 (velocity p w)) :=
    ((g.const_mul 27).mul (((b.vel.const_mul 2).mul h).sub
      ((g.const_mul 3).mul a.vel))).div ((h.pow 4).const_mul 4) (by simp [hn])
  exact ⟨h.eventually_ne hn,((g.pow 2).const_mul 27).div ((h.pow 3).const_mul 4)
    (by simp [hn]),(e.P.mul e.ζ).mul (Complex.continuous_im.continuousAt.tendsto.comp d)⟩

end Limit

end
end Tidal.Finite
