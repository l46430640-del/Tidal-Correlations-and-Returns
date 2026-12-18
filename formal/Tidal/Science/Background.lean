import Tidal.Science.Section
import Tidal.Rigidity.Patch

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The unperturbed development agrees with the exact radial wave
across the entire circle, including the poles. -/

open Domain Vacuum Selection
variable {δ d C σ l c r t x : ℝ} {u : Flux.Base} {D : Set ℝ} {a : Train}

theorem original {z : Domain.Solution (u 0)} (hz : Global z (initial u c l r 0))
    (ha : Launch a (datum u l)) (hq : Data.Tail a.o C) (ht : a.o.a ≤ t) (x : ℝ) :
    z.field (a.o.T t,x) = radial a.o c (t,x) := by
  apply uniqueness (z := z) (hq.speedOn _) (launch_T ha).ge ht
    (radial_cont a.o c t x) (radial_track a.o c)
  · intro p hp
    have hn := a.o.npos hp.1.1
    change a.o.n p.1*(1/a.o.n p.1) = 1
    field_simp
  rintro ⟨s,y⟩ _ he
  change s = a.o.a at he
  subst s
  rw [pull,launch_T ha,hz.1,matching ha (Data.matches_zero ha c r y)]

namespace Family
variable (p : Family δ d C σ l c u D)

theorem radial_background (ht : (p.f 0).o.a ≤ t) (x : ℝ) :
    (p.world 0).space.field ((p.f 0).o.T t,x) = radial (p.f 0).o c (t,x) :=
  original (p.world 0).evolves p.experiment.base.1
    (Data.tail p.setup.family p.selection.base p.experiment.base.1) ht x

theorem unperturbed (ht : (p.f 0).o.a ≤ t) (x : ℝ) :
    Local (p.world 0).g (p.f 0).o c t x := by
  apply from_patch (p.world 0).regular (A := u 0) (θ := fun _ => x) _ ht
  intro t _
  exact Eventually.of_forall fun y hy => p.radial_background hy _

theorem wave (ht : (p.f 0).o.a ≤ t) (x : ℝ) :
    let o := (p.f 0).o
    let g := (p.world 0).g
    let b := site o t x
    1/g.Y b = cosh (o.s t)-cos x*sinh (o.s t) ∧
      g.A b = (c-2*o.h o.a)+2*o.h t-o.p t*cos x ∧
      g.m b = 1/o.n t ∧ g.φ b = o.φ t ∧ g.G b = Frame.A₁ o c t x ∧ g.H b = Frame.A₂ o t := by
  have h := (p.unperturbed ht x).point ht
  refine ⟨congrFun h 6,?_,congrFun h 0,congrFun h 1,congrFun h 8,congrFun h 9⟩
  have he : (p.world 0).g.A (site (p.f 0).o t x) = Frame.shear (p.f 0).o c t x := congrFun h 7
  rw [he,Frame.shear]
  ring

theorem entire : Rigidity.region (p.world 0).space (p.f 0).o c = Rigidity.active (p.f 0).o := by
  refine Subset.antisymm (interior_subset.trans inter_subset_left) ?_
  apply interior_maximal _ (Rigidity.opened _)
  exact fun y hy => ⟨hy,p.radial_background (le_of_lt hy) _⟩

end Family

end
end Tidal.Letter
