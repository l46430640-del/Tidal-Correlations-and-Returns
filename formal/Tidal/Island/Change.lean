import Tidal.Mosaic.Refuge

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Island
noncomputable section
open scoped NNReal

open Real LocalWave Weaver Quadrature
open scoped ContDiff ENat
variable {A B x y z t v C ρ P : ℝ} {W : Wave} {J K : Set ℝ}
  {g : World} {a : ℝ → ℝ} {u b : Values} {p : Point}

/-- Representation on the original spatial cover, centered at z. -/
def state (t : ℝ) (u : Values) (q : ℝ) : Reduced.Vector :=
  Reduced.join (AreaWave.pack (-t-u .l) (2*u .d-log 2)
    (u .w) (gradient t u) (amplitude t u) (shear u)) (u .f) q

def sheet (W : Wave) (z : ℝ) (p : Point) :=
  state p.1 (W.y p.1 (p.2-z)) (W.q p.1 (p.2-z))

theorem light (t : ℝ) (u : Values) (q : ℝ) :
    Reduced.speed (state t u q) = speed t u := by
  change exp (-t-u .l) = _
  rw [exp_sub,div_eq_mul_inv,speed,inverse,exp_neg (u .l)]

theorem pde (t : ℝ) (u : Values) (q : ℝ) :
    Reduced.system.F (t,state t u q) = Reduced.join
      (AreaWave.pack (D u^2/2-1) (2+D u^2/2-normSq t u/2)
        (D u^2/2*u .w+amplitude t u^2-shear u^2)
        ((D u^2/2-1)*gradient t u)
        (D u^2/2*amplitude t u-(1+u .w)*amplitude t u+gradient t u*shear u)
        (D u^2/2*shear u+u .w*shear u-gradient t u*amplitude t u)) (u .w) (current t u) := by
  have he : exp (2*u .d-log 2) = D u^2/2 := by
    rw [exp_sub,exp_log two_pos,two_mul,exp_add,D,pow_two]
  apply (Reduced.join_eq ..).mpr
  change (AreaWave.force (AreaWave.pack _ _ _ _ _ _) = _) ∧ _ ∧ _
  have plus (x y : ℝ) : (x+y+(x-y))/2 = x := by ring
  have minus (x y : ℝ) : (x+y-(x-y))/2 = y := by ring
  refine ⟨?_,?_,?_⟩
  · simp only [AreaWave.force,AreaWave.pack,Matrix.cons_val,
      he,plus,minus,normSq]
    rw [show (u .w^2+gradient t u^2+amplitude t u^2+shear u^2) =
      (u .w^2+amplitude t u^2+gradient t u^2+shear u^2) by ring]
  · exact plus _ _
  · simp only [Reduced.six,Reduced.join,Reduced.height,state,AreaWave.pack,Matrix.cons_val,plus,
      current,amplitude,Z]
    ring

def rates (t : ℝ) (u : Values) : Reduced.Vector :=
  Reduced.join ![0,0,-speed t u,speed t u,-speed t u,speed t u] 0 0

theorem transport (t : ℝ) (u : Values) (q : ℝ) :
    Reduced.system.V (t,state t u q) = rates t u := by
  have he : exp (-t-u .l) = speed t u := light t u q
  simp only [Reduced.system,Reduced.speeds,Reduced.six,Reduced.join,AreaWave.speeds,
    state,AreaWave.pack,Matrix.cons_val,he,rates]

theorem from_trace (h : Mosaic.Model A ρ C J W) (hx : |x-z| ≤ ρ) :
    Reduced.slice A ((Collar.trace W A).move (-z)) x = sheet W z (A,x) := by
  have ht := h.exact _ hx A le_rfl
  have hh := Collar.trace_valid h.regular hx ht
  have hv : (Collar.trace W A).values (x-z) = W.y A (x-z) := by
    funext i
    cases i <;> first | rfl | exact ht.slope | exact log_exp _
  have hu (i) := hh.rates A i
  simp only [hv] at hu
  rw [Reduced.slice,Moor.move,← sub_eq_add_neg,Moor.data,hu,hu,hu,hu]
  change Reduced.join (AreaWave.pack (-A-log (exp _)) _ _ _ _ _) _ _ = _
  rw [log_exp]
  rfl

theorem initial (hg : Solution P g) (h : Mosaic.Model A ρ C J W) (hx : |x-z| ≤ ρ)
    (he : (g.record A).Germ ((Collar.trace W A).move (-z)) x) :
    sheet W z (A,x) = Reduced.full g (A,x) := by
  rw [← from_trace h hx,← Reduced.germ he,Reduced.slice,hg.rebuild]
  rfl

end
end Tidal.Island
