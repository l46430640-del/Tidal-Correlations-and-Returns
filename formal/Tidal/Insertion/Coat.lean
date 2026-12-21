import Tidal.Insertion.Patch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
open Homogeneous
variable {w : Turn.State} {ν : ℝ}
open Collar

def coat (F : ℝ) (u : Piece) : Piece where
  p
    | .f => fun x => u.p .f x+F
    | .M => fun x => exp F*u.p .M x
    | .F => fun x => exp (-F)*u.p .F x
    | .n => u.p .n
    | .w => u.p .w
  d := u.d
  q := fun x => exp (-F)*u.q x

theorem coated (F E : ℝ) (G : World) :
    (act F G).record E = coat F (G.record E) := by
  apply Piece.ext
  intro x
  refine ⟨fun j => ?_,rfl,rfl⟩
  cases j <;> try rfl
  · simp only [World.record,act,coat,World.density,World.ell,exp_add]
    ring
  simp only [World.record,act,coat,World.density,World.ell,neg_add,exp_add]
  ring

def data (o : Turn.Orbit) (ν θ : ℝ) : Turn.State :=
  ![ν,θ,o.p 0,log (o.n 0),log (o.φ 0)]

def shift (g : World) (o : Turn.Orbit) (ν θ F : ℝ) :=
  exp F*g.q (0,0) + (o.p 0*cos θ-2*o.h 0)/ν

theorem shear_eq (hd : 0 < d) (hx : x ∈ Ioo d (P-d)) (hν : ν ≠ 0)
    (g : World) (o : Turn.Orbit) (θ E : ℝ) :
    let w := data o ν θ
    let F := scale g E w
    shear g E P d w x = exp (-F)*Landing.potential o ν (shift g o ν θ F) 0 (θ+ν*x) := by
  dsimp only
  simp only [shear,plateau hd hx,data,Matrix.cons_val_zero,Matrix.cons_val_one,
    show ![ν,θ,o.p 0,log (o.n 0),log (o.φ 0)] 2 = o.p 0 from rfl,
    explicit hν,Landing.potential,shift]
  rw [exp_neg]
  field_simp
  ring

theorem interior (hd : 0 < d) (hx : x ∈ Ioo d (P-d)) (hν : ν ≠ 0) (ha : o.a = 0)
    (hs : o.s 0 = 0) (g : World) (θ E : ℝ) :
    let w := data o ν θ
    let F := scale g E w
    (patch g E P d w).Same (coat F (base o ν (shift g o ν θ F) 0 θ)) x := by
  let w := data o ν θ
  let F := scale g E w
  let c := shift g o ν θ F
  have he : shear g E P d w =ᶠ[𝓝 x] fun x => exp (-F)*(base o ν c 0 θ).q x :=
    (isOpen_Ioo.eventually_mem hx).mono fun _ hy => shear_eq hd hy hν g o θ E
  have hv := base_valid ha.le hν c θ x
  have hm := plateau hd hx
  have hj := (nested hd (hm.trans_ne one_ne_zero : mask P d x ≠ 0)).self_of_nhds
  have hn := o.npos ha.le
  refine ⟨fun j => ?_,?_,he.self_of_nhds⟩
  · cases j
    · simp [patch,coat,Collar.base,Landing.original,Takeoff.circle,Frame.cone,hs,hj,scale]
    · simp [patch,coat,Collar.base,Landing.original,Takeoff.circle,Frame.tilt,Frame.cone,
        data,hs,hm,exp_log hn]
    · simp [patch,coat,Collar.base,Landing.original,Takeoff.circle,data,hm,exp_log hn]
    · simp [patch,coat,Collar.base,Landing.original,Takeoff.circle,hs]
    change deriv (shear g E P d w) x = exp (-F)*(base o ν c 0 θ).p .F x
    rw [he.deriv_eq,deriv_const_mul _ (hv.potential.differentiableAt (by simp)),hv.exact]
  simp [patch,coat,Collar.base,Landing.twist,data,delta,hj]

end
end Tidal.Insertion
