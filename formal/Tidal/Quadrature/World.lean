import Tidal.Quadrature.Potential

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Quadrature
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Evolve
open scoped ContDiff ENat
variable {A B P t x κ θ c : ℝ} {F G Q : Scalar} {v : Sheet} {p : Collar.Piece}
  {o : Turn.Orbit} {f : ℝ → ℝ}
variable {R : Row} {j : Fin 6} {r : Point}
open Amplify

structure World where
  v : Sheet
  f : Scalar
  q : Scalar

structure Solution (P : ℝ) (g : World) : Prop where
  driven : Driven g.v (fun _ => 1) P
  balanced : ∀ t, Moor.balance (row g.v t)
  first : Smooth P g.f
  second : Smooth P g.q
  height : ∀ p, Along p T g.f (w g.v p)
  tilt : ∀ p, ang g.f p = y g.v p/a g.v p
  potential : ∀ p, Along p T g.q (flux g.f g.v p)
  shear : ∀ p, ang g.q p = factor g.f p*z g.v p/a g.v p

structure Through (P A : ℝ) (p : Collar.Piece) (g : World) : Prop extends Solution P g where
  start : row g.v A = Moor.data A p
  initial_f : cut g.f A = p.p .f
  initial_q : cut g.q A = p.q

variable {g : World}

theorem Through.run (h : Through P A p g) : Moor.Run P A (Moor.data A p) g.v :=
  ⟨h.driven,h.start,h.balanced⟩

theorem Through.loop (h : Through P A p g) : Function.Periodic p.q P := by
  rw [← h.initial_q]
  exact h.second.loop A

theorem speed_at (hp : ∀ x, p.Valid x) (hv : row v A = Moor.data A p) (x : ℝ) :
    a v (A,x) = exp (-A)/p.p .n x := by
  have he : v (A,x) = Moor.data A p x := congrFun hv x
  unfold a l
  rw [he]
  change exp (-A-log (p.p .n x)) = _
  rw [exp_sub,exp_log (hp x).positive]

theorem ang_initial (hf : Smooth P F) (he : cut F A = f) (x : ℝ) :
    ang F (A,x) = deriv f x := by
  rw [← he,slope_eq]
where
  slope_eq : deriv (cut F A) x = ang F (A,x) := congrFun (Evolve.slope hf.smooth A) x

theorem gradients (hp : ∀ x, p.Valid x) (hv : row v A = Moor.data A p)
    (hf : Smooth P F) (he : cut F A = p.p .f) (hq : Smooth P Q) (ht : cut Q A = p.q) (x : ℝ) :
    ang F (A,x) = y v (A,x)/a v (A,x) ∧ ang Q (A,x) = factor F (A,x)*z v (A,x)/a v (A,x) := by
  have hy : y v (A,x) = p.U A 2 x := by
    change Y (row v A) x = _
    rw [hv,(Moor.entries p A x).2.1]
  have hz : z v (A,x) = p.U A 3 x := by
    change N (row v A) x = _
    rw [hv,(Moor.entries p A x).2.2.2]
  have hn := (hp x).positive
  rw [ang_initial hf he,ang_initial hq ht,hy,hz,speed_at hp hv,(hp x).exact,factor,
    show F (A,x) = p.p .f x from congrFun he x,neg_add,exp_add,exp_neg (p.p .f x)]
  simp only [Collar.Piece.U]
  constructor <;> field_simp

theorem extend (hp : ∀ x, p.Valid x) (hl : p.move P = p)
    (hv : Moor.Run P A (Moor.data A p) v) :
    ∃ g, Through P A p g ∧ g.v = v := by
  have hh := hv.driven
  let F := integrate A (p.p .f) (w v)
  let Q := integrate A p.q (flux F v)
  have h₁ : Smooth P F := smooth_integrate _
    (contDiff_iff_contDiffAt.mpr fun x => (hp x).smooth .f)
    (fun x => congrArg (fun a : Collar.Piece => a.p .f x) hl) (sm_w hh)
  have h₂ : Smooth P Q := smooth_integrate _
    (contDiff_iff_contDiffAt.mpr fun x => (hp x).potential)
    (fun x => congrArg (fun a : Collar.Piece => a.q x) hl) (flux_smooth hh h₁)
  have hf : cut F A = p.p .f := initial ..
  have hq : cut Q A = p.q := initial ..
  have ht := step (sm_w hh) h₁
  have hu := step (flux_smooth hh h₁) h₂
  have hx := gradients hp hv.start h₁ hf h₂ hq
  have hs := slope_f hh h₁ ht (fun x => (hx x).1)
  exact ⟨⟨v,F,Q⟩,⟨⟨hh,hv.balanced,h₁,h₂,ht,hs,hu,
    slope_q hh h₁ h₂ ht hs hu (fun x => (hx x).2)⟩,hv.start,hf,hq⟩,rfl⟩

end
end Tidal.Quadrature
