import Tidal.Homogeneous.Uniform
import Tidal.Homogeneous.Roots

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Homogeneous
noncomputable section
open scoped NNReal

open Real Quadrature AreaWave Evolve Amplify
open scoped ContDiff ENat
variable {g G : World} {P t s x y A B C α β q : ℝ} {p : Weaver.Point}
open Collar

def seed (n w d f q : ℝ) : Piece :=
  ⟨fun j _ => match j with
    | .n => n
    | .w => w
    | .f => f
    | _ => 0,fun _ => d,fun _ => q⟩

theorem seed_valid {n : ℝ} (hn : 0 < n) (w d f q x : ℝ) :
    (seed n w d f q).Valid x := by
  refine ⟨fun _ => contDiffAt_const,contDiffAt_const,contDiffAt_const,hn,?_,?_⟩
  · exact deriv_const _ _
  simp [Piece.constraint,seed]

theorem active (A n w d f q x : ℝ) (hw : w ≠ 0) :
    0 < Moor.energy (Moor.data A (seed n w d f q)) x := by
  unfold Moor.energy
  rw [(Moor.entries ..).1]
  have he : (seed n w d f q).U A 0 x ≠ 0 := hw
  positivity

theorem Branch.seed (h : Branch P g) (A : ℝ) :
    g.record A = Homogeneous.seed (density g A) (velocity g A) (twist g A)
      (g.f (A,0)) (g.q (0,0)) := by
  apply Piece.ext
  intro x
  obtain ⟨hu,_,hz⟩ := h.quiet A x
  refine ⟨fun j => ?_,?_,h.shear_zero _⟩
  · cases j
    · exact h.uniformF A x
    · change AreaWave.w g.v (A,x) = velocity g A
      rw [AreaWave.w,h.sheet]; rfl
    · change g.density (A,x) = density g A
      rw [World.density,World.ell,l,h.sheet]; rfl
    · simp [World.record,Homogeneous.seed,hu]
    · simp [World.record,Homogeneous.seed,hz]
  change g.twist (A,x) = twist g A
  rw [World.twist,AreaWave.b,h.sheet]
  rfl

theorem start {n v : ℝ} (hp : 0 < P) (hn : 0 < n) (hv : 0 < v)
    (A d f q : ℝ) : ∃ g, Branch P g ∧ density g A = n ∧ velocity g A = v ∧
      twist g A = d ∧ g.f (A,0) = f ∧ g.q (A,0) = q := by
  have he := seed_valid hn v d f q
  obtain ⟨g,hg⟩ := Reduced.global he (by rfl) hp ⟨0,active A n v d f q 0 hv.ne'⟩
  have h₀ := World.inverse hg he
  have hi := uniform hp hg.toSolution (A := A) (by
    intro x
    rw [Reduced.through hg,Reduced.through hg]
    simp [Reduced.slice,Moor.data,Piece.U,seed])
  have h₁ : velocity g A = v := congrArg (fun p : Piece => p.p .w 0) h₀
  have hm : mixed g A = 0 := congrArg (fun p : Piece => p.p .M 0) h₀
  exact ⟨g,hi.branch hm (hv.trans_eq h₁.symm),congrArg (fun p : Piece => p.p .n 0) h₀,
    h₁,congrArg (fun p : Piece => p.d 0) h₀,congrArg (fun p : Piece => p.p .f 0) h₀,
    congrArg (fun p : Piece => p.q 0) h₀⟩

end
end Tidal.Homogeneous
