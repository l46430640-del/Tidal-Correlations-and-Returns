import Tidal.Recover.Match

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Recover
noncomputable section
open scoped NNReal

open Real Weighted Weaver Evolve Turn Landing
open Collar hiding cut
open scoped ContDiff ENat
variable {A B H t u s x κ θ c P a b δ r C ε q : ℝ} {k j m : ℕ} {o : Orbit}
  {F G : Scalar} {g : Quadrature.World} {p : Piece} {K J : Set ℝ}
variable {w : ℝ}

structure Near (A : ℝ) (k : ℕ) (E : ℝ) (p d : Piece) : Prop where
  diagonal : ∀ x, Amplify.Delta 1 k x E (Moor.data A p) (Moor.data A d)
  height : ∀ x, Control 1 k x (p.p .f-d.p .f) E
  potential : ∀ x, Control 1 k x (p.q-d.q) E

structure Strip (o : Orbit) (κ c θ t : ℝ) (k : ℕ) (g : Quadrature.World) : Prop where
  active : o.a ≤ t
  positive : 0 ≤ clock o κ t
  waves : Moor.Close o κ θ t k g.v
  near : ∀ u ∈ Icc o.a t, Near (clock o κ u) k (exp (-3*clock o κ t))
    (g.record (clock o κ u)) (base o (exp κ) c u θ)

theorem Low.strip (hl : Low o κ c θ k C) (ht : o.a ≤ t)
    (ha : 0 ≤ clock o κ t)
    (hb : budget k C*((1+(clock o κ t-clock o κ o.a))*exp (-4*clock o κ t)) ≤
      exp (-3*clock o κ t))
    (hw : 0 < w) (hu : w ≤ exp (-clock o κ t/2)) (hb' : 0 ≤ B)
    (he : B ≤ exp (clock o κ t)) (hm : k+10 ≤ m)
    (h : Quadrature.Through P (clock o κ t) p g)
    (hc : ∀ x, Cost (clock o κ t) w B (m-1) p (base o (exp κ) c t θ) x)
    (hv : Moor.Close o κ θ t k g.v) :
    Strip o κ c θ t k g := by
  refine ⟨ht,ha,hv,fun u h₀ => ?_⟩
  have hf (x : ℝ) := by
    obtain ⟨h₁,h₂⟩ := initial ht ha hw hu hb' he hm h (hc x)
    exact hl.propagate ht h.toSolution hv ha hb h₁ h₂ (Barrier.reach h₀)
  have h₁ : cut (df g o κ θ) (Barrier.start o u) = (g.record (clock o κ u)).p .f -
      (base o (exp κ) c u θ).p .f := by
    funext y
    simp only [cut,df,pull,Barrier.clock,originalF,Barrier.initial h₀.1,Pi.sub_apply]
    rfl
  have h₂ : cut (dq g o κ c θ) (Barrier.start o u) = (g.record (clock o κ u)).q -
      (base o (exp κ) c u θ).q := by
    funext y
    simp only [cut,dq,pull,Barrier.clock,originalQ,Barrier.initial h₀.1,Pi.sub_apply]
    rfl
  refine ⟨?_,fun x => h₁ ▸ (hf x).1,fun x => h₂ ▸ (hf x).2⟩
  rw [h.toSolution.rebuild,Moor.radial h₀.1]
  exact fun x i => (hv u h₀ x i).mono (exp_le_exp.mpr (by linarith only [ha]))

theorem Strip.lower (h : Strip o κ c θ t k g) (hj : j ≤ k) : Strip o κ c θ t j g := by
  refine ⟨h.active,h.positive,fun u hu x i => (h.waves u hu x i).lower hj,fun u hu => ?_⟩
  have hh := h.near u hu
  exact ⟨fun x i => (hh.diagonal x i).lower hj,fun x => (hh.height x).lower hj,
    fun x => (hh.potential x).lower hj⟩

end
end Tidal.Recover
