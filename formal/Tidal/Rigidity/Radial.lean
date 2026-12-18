import Tidal.Rigidity.Arithmetic

open Set Filter Topology Real
namespace Tidal.Rigidity
noncomputable section
open scoped Classical
open Turn Tidal.Frame

/-! Twelve functions suffice, including the three inverse
factors. The domain is the whole open cylinder in its cover. -/

def active (o : Orbit) : Set Base := {x | o.a < x.1}

def atoms (o : Orbit) : Set FieldOn :=
  {fun x => o.R x.1, fun x => o.n x.1, fun x => o.p x.1, fun x => o.h x.1, fun x => o.φ x.1,
   fun x => sinh (o.s x.1), fun x => cosh (o.s x.1), fun x => sin x.2, fun x => cos x.2,
   fun x => (o.R x.1)⁻¹, fun x => (o.φ x.1)⁻¹, fun x => (cone (o.s x.1) x.2)⁻¹}

def radial (o : Orbit) := Algebra.adjoin ℝ (atoms o)

theorem fg (o : Orbit) : (radial o).FG :=
  Subalgebra.fg_def.mpr ⟨atoms o,by unfold atoms; simp,rfl⟩

theorem opened (o : Orbit) : IsOpen (active o) := isOpen_lt continuous_const continuous_fst

theorem convex (o : Orbit) : Convex ℝ (active o) := by
  intro x hx y hy a b ha hb he
  change o.a < a*x.1+b*y.1
  rcases ha.eq_or_lt with rfl|ha'
  · rw [zero_add] at he
    rwa [zero_mul,zero_add,he,one_mul]
  linarith only [mul_lt_mul_of_pos_left (show o.a < x.1 from hx) ha',
    mul_le_mul_of_nonneg_left (show o.a ≤ y.1 from le_of_lt hy) hb,
    congrArg (· *o.a) he]

macro "by_atoms" : tactic =>
  `(tactic| (repeat' first
    | assumption | exact const_mem _ _
    | (apply Algebra.subset_adjoin; solve | simp [atoms])
    | apply mem_div | apply mem_add | apply mem_sub | apply mem_mul | apply mem_pow
    | apply mem_neg))

variable (o : Orbit)

theorem closed_area : Closed (active o) (radial o) (fun x => o.R x.1) :=
  temporal (g := fun t => -o.n t*o.R t) (fun x hx => (o.flow _ (le_of_lt hx)).hR) (by by_atoms)

theorem closed_twist : Closed (active o) (radial o) (fun x => o.φ x.1) :=
  temporal (g := fun t => (4*o.n t-2*o.h t)*o.φ t)
    (fun x hx => (o.flow _ (le_of_lt hx)).hφ) (by by_atoms)

theorem closed_sinh : Closed (active o) (radial o) (fun x => sinh (o.s x.1)) :=
  temporal (g := fun t => cosh (o.s t)*o.p t)
    (fun x hx => (o.flow _ (le_of_lt hx)).hs.sinh) (by by_atoms)

theorem closed_cosh : Closed (active o) (radial o) (fun x => cosh (o.s x.1)) :=
  temporal (g := fun t => sinh (o.s t)*o.p t)
    (fun x hx => (o.flow _ (le_of_lt hx)).hs.cosh) (by by_atoms)

theorem closed_cos : Closed (active o) (radial o) (fun x => cos x.2) :=
  spatial (g := fun t => -sin t) Real.hasDerivAt_cos (by by_atoms)

theorem closed_cone : Closed (active o) (radial o) (fun x => cone (o.s x.1) x.2) :=
  (closed_cosh o).sub ((closed_cos o).mul (closed_sinh o) (by by_atoms) (by by_atoms))

theorem stable : Stable (active o) (radial o) := by
  apply generate
  intro f hf
  simp only [atoms,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_area o
  · exact temporal (g := fun t => -o.φ t/2)
      (fun _ hx => (o.flow _ (le_of_lt hx)).hn) (by by_atoms)
  · exact temporal (g := fun t => -(o.R t)^2*sinh (o.s t)*cosh (o.s t))
      (fun _ hx => (o.flow _ (le_of_lt hx)).hp) (by by_atoms)
  · exact temporal (g := fun t => -(o.R t*sinh (o.s t))^2/2)
      (fun _ hx => o.dh (le_of_lt hx)) (by by_atoms)
  · exact closed_twist o
  · exact closed_sinh o
  · exact closed_cosh o
  · exact spatial Real.hasDerivAt_sin (by by_atoms)
  · exact closed_cos o
  · exact (closed_area o).inv (fun _ hx => (o.rpos (le_of_lt hx)).ne') (by by_atoms)
  · exact (closed_twist o).inv (fun _ hx => (o.φpos (le_of_lt hx)).ne') (by by_atoms)
  exact (closed_cone o).inv (fun _ _ => (cone_pos ..).ne') (by by_atoms)

end
end Tidal.Rigidity
