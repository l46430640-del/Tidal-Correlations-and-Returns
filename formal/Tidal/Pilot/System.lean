import Tidal.Pilot.Confined

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}
variable {m : Charge}
variable {h : Form} {p₀ : Plane} {γ : ℝ → Plane} {f : ℝ → ℝ} {u v b : ℝ}
open Form
structure System (P : ℝ) where
  form : Form
  valid : Valid P form
  pos : 0 < P

def model (hg : Solution P g) (hp : 0 < P) (hm : 0 < m.twist) : System P :=
  ⟨metric g m,valid hg hm,hp⟩

namespace System
variable (d : System P) {y z : Phase} {α β : ℝ → Phase} {p₁ : Plane}

def flow (t : ℝ) (y : Phase) :=
  (ODE.ray (smooth (k := 1) d.valid) (confined d.valid d.pos y)).choose t

@[simp] theorem start (y : Phase) : d.flow 0 y = y :=
  (ODE.ray (smooth (k := 1) d.valid) (confined d.valid d.pos y)).choose_spec.1

theorem rate (y : Phase) (ht : 0 ≤ t) :
    HasDerivAt (fun s => d.flow s y) (d.form.field (d.flow t y)) t :=
  (ODE.ray (smooth (k := 1) d.valid) (confined d.valid d.pos y)).choose_spec.2 t ht

theorem arc (y : Phase) (t : ℝ) :
    ODE.Arc d.form.field y t (fun s => d.flow s y) := ⟨d.start y,fun _ hu => d.rate _ hu.1⟩

theorem proj (y : Phase) (ht : 0 ≤ t) : (d.flow t y).1 = y.1+t :=
  Form.time (d.arc y t) (right_mem_Icc.mpr ht)

theorem add (y : Phase) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    d.flow (s+t) y = d.flow s (d.flow t y) := by
  have ha : ODE.Arc d.form.field (d.flow t y) s (fun u => d.flow (u+t) y) := by
    refine ⟨by simp,fun u hu => ?_⟩
    exact HasDerivAt.comp_add_const u t (f := fun v => d.flow v y) (d.rate _ (add_nonneg hu.1 ht))
  exact ha.unique (d.arc ..) (smooth (k := 1) d.valid) (right_mem_Icc.mpr hs)

theorem reverse (y : Phase) (t : ℝ) :
    ODE.Arc (-d.form.field) (d.flow t y) t (fun s => d.flow (t-s) y) := by
  refine ⟨by simp,fun u hu => ?_⟩
  have hd := (d.rate y (sub_nonneg.mpr hu.2)).scomp u ((hasDerivAt_id' u).const_sub t)
  simpa [Function.comp_def] using hd

theorem inj (ht : 0 ≤ t) : Function.Injective (d.flow t) := by
  intro y z he
  have hz := d.reverse z t
  rw [← he] at hz
  have hu := (d.reverse y t).unique hz (smooth (k := 1) d.valid).neg (right_mem_Icc.mpr ht)
  simpa using hu

def step (A t : ℝ) (x : Plane) := (d.flow t (A,x)).2
def launch (A T : ℝ) := d.step A (T-A)

@[simp] theorem step_zero (A : ℝ) (x : Plane) : d.step A 0 x = x := by simp [step]

@[simp] theorem launch_start (A : ℝ) (x : Plane) : d.launch A A x = x := by simp [launch]

theorem step_inj (A : ℝ) (ht : 0 ≤ t) : Function.Injective (d.step A t) := by
  intro p q he
  have hh : d.flow t (A,p) = d.flow t (A,q) := Prod.ext (by rw [d.proj _ ht,d.proj _ ht]) he
  exact congrArg Prod.snd (d.inj ht hh)

theorem step_add (A : ℝ) (p : Plane) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    d.step A (s+t) p = d.step (A+t) s (d.step A t p) := by
  rw [step,d.add _ hs ht,← show (d.flow t (A,p)).1 = A+t from d.proj _ ht]
  rfl

theorem flight (ht : A ≤ t) (x : Plane) :
    Flight d.form (fun u => d.launch A u x) t := by
  have hd := Form.law (d.arc (A,x) (t-A)) (right_mem_Icc.mpr (sub_nonneg.mpr ht))
  simp only [add_sub_cancel] at hd
  exact hd.comp_sub_const t A

theorem unique (ht : A ≤ t) (hf : ∀ u ∈ Icc A t, Flight d.form γ u) :
    d.launch A t (γ A) = γ t := by
  have ha : ODE.Arc d.form.field (A,γ A) (t-A) (fun s => (A+s,γ (A+s))) := by
    refine ⟨by simp,fun s hs => ?_⟩
    have hd := hf (A+s) ⟨le_add_of_nonneg_right hs.1,by linarith only [hs.2]⟩
    have he := hd.scomp s ((hasDerivAt_id' s).const_add A)
    simp only [one_smul] at he
    exact ((hasDerivAt_id' s).const_add A).prodMk he
  have hh := (d.arc _ _).unique ha (smooth (k := 1) d.valid)
    (right_mem_Icc.mpr (sub_nonneg.mpr ht))
  simpa [launch,step] using congrArg Prod.snd hh

end System

end
end Tidal.Pilot
