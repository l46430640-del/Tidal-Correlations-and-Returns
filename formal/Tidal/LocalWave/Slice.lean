import Tidal.LocalWave.Constraint
import Tidal.Strip.Accurate

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {u : α × ℝ → X → State}
variable {s : Scale α} {a b : α → ℝ}
  {r t w : α → X → State}

def fields (u : α × ℝ → X → State) (a : α → ℝ) (i : α) := u (i,a i)

def dx (e : X) (r : α → X → State) (i : α) (x : X) (j : Slot) :=
  Jets.D e (fun y => r i y j) x

def Match (s : Scale α) (R : Submodule ℝ X) (a : α → ℝ) (r t : α → X → State) :=
  ∀ j, Accurate s R a (fun i x => r i x j) (fun i x => t i x j)

theorem Match.trans (hr : Match s R a r t) (ht : Match s R a t w) (ha : Late s a) :
    Match s R a r w := fun j => (hr j).trans (ht j) ha

theorem Match.symm (hr : Match s R a r t) : Match s R a t r := fun j => (hr j).symm

theorem Match.of_eq (hr : ∀ᶠ z in (s.space X).l, r z.1 z.2 = t z.1 z.2) :
    Match s R a r t := fun j => .of_eq (hr.mono fun _ h => congrFun h j)

def Valid (s : Scale α) (e : X) (r : α → X → State) :=
  ∀ᶠ z in (s.space X).l, dx e r z.1 z.2 .f = r z.1 z.2 .s ∧
    residual (r z.1 z.2) (dx e r z.1 z.2) = 0

theorem dx_eq (e : X) (h : ∀ᶠ z in (s.space X).l, r z.1 z.2 = t z.1 z.2) :
    ∀ᶠ z in (s.space X).l, dx e r z.1 z.2 = dx e t z.1 z.2 := by
  filter_upwards [Scale.uniform_near h] with z hz
  funext j
  have he : (fun x => r z.1 x j) =ᶠ[𝓝 z.2] (fun x => t z.1 x j) :=
    hz.mono fun _ hx => congrFun hx j
  exact (Jets.D_congr e he).self_of_nhds

theorem Valid.congr (hr : Valid s e r)
    (h : ∀ᶠ z in (s.space X).l, r z.1 z.2 = t z.1 z.2) : Valid s e t := by
  filter_upwards [hr,h,dx_eq e h] with z hz he hd
  rwa [← hd,← he]

theorem Exact.valid (q : Exact B R e u) (ha : ∀ᶠ i in B.base.l, a i ∈ B.times i) :
    Valid B.base e (fields u a) :=
  ((Band.at_time ha).space X).tends.eventually (q.1.slope.and q.2)

end
end Tidal.LocalWave
