import Tidal.LocalWave.Physical
import Tidal.Bounds.RealAxis
import Tidal.Strip.Integral

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {s : Scale α} {p : α → P} {a : α → ℝ} {ha : Late s a} {S : Submodule ℝ P}
  {u : α × ℝ → ℂ × P → State} {Q : α × ℝ → ℂ × P → ℂ}

def onRay (u : α × ℝ → ℂ × P → State) (Q : α × ℝ → ℂ × P → ℂ)
    (p : α → P) (c : α → ℝ) (i : α) : Wave where
  y t x := restrict (u (i,t) (x,p i))
  q t x := (Q (i,t) (x,p i)).re + c i

theorem real_velocity {t : ℝ} {f : ℝ → ℂ} {b : ℂ} {A : Set ℝ}
    (h : HasDerivWithinAt f b A t) :
    HasDerivWithinAt (fun x => (f x).re) b.re A t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h

def OnAxis (i : α) (t : ℝ) (x : ℝ) (p : α → P) : (α × ℝ) × (ℂ × P) :=
  ((i,t),(x,p i))

omit [FiniteDimensional ℂ P] [NormedSpace ℂ P] in
theorem ray_slice {r : (α × ℝ) × (ℂ × P) → Prop} (hp : Tiny s a p)
    (h : ∀ᶠ z in ((Band.ray ha).space (ℂ × P)).l, r z) :
    ∀ᶠ z in (s.space ℝ).l, ∀ t ≥ a z.1, r (OnAxis z.1 t z.2 p) :=
  (real_axis hp ha).tends.eventually (slices.mp h)

theorem Model.real_solution
    (h : Model (Band.ray ha) (plane S) (Jets.axis P) u Q)
    (hp : Tiny s a p) (hr : ∀ᶠ i in s.l, p i ∈ S) (c : α → ℝ) :
    ∀ᶠ z in (s.space ℝ).l, ∀ t ≥ a z.1, (onRay u Q p c z.1).At (a z.1) t z.2 := by
  have hf := h.exact.1
  have hq := h.potential
  have hu := eventually_all.mpr hf.reg
  have hv := eventually_all.mpr fun j => (hf.reg j).spatial (axis_real S)
  have ht := eventually_all.mpr hf.time
  have hm := hu.and (hv.and (ht.and (hf.slope.and (h.exact.2.and (hq.time.and
    (hq.reg.diff.and (hq.space.value hq.reg)))))))
  filter_upwards [ray_slice hp hm,Scale.lift ℝ hr] with z hz h' t ha'
  rcases z with ⟨i,x⟩
  obtain ⟨hy,hv,ht,hs,hc,hqt,hqd,hqs⟩ := hz t ha'
  let w := onRay u Q p c i
  have hx : ((x:ℂ),p i) ∈ plane S := ⟨rfl,h'⟩
  have hy' : complexify (w.y t x) = u (i,t) (x,p i) :=
    of_real (fun j => (hy j).real hx)
  have hd (j : Slot) : HasDerivAt (fun r => w.y t r j)
      (jet (Jets.axis P) u (i,t) (x,p i) j).re x :=
    Jets.line_deriv (hy j).diff
  have hv' : complexify (w.grad t x) = jet (Jets.axis P) u (i,t) (x,p i) := by
    have eq : w.grad t x = restrict (jet (Jets.axis P) u (i,t) (x,p i)) :=
      funext fun j => (hd j).deriv
    rw [eq]
    exact of_real (fun j => (hv j).real hx)
  refine ⟨?_,fun j => (hd j).differentiableAt,(hd .f).deriv.trans (congrArg Complex.re hs),
    ?_,?_,?_⟩
  · intro j
    have H := evolution_cast t (w.y t x) (w.grad t x)
    rw [hy',hv'] at H
    have he : evolution t (w.y t x) (w.grad t x) j =
        (velocity (Jets.axis P) u (i,t) (x,p i) j).re :=
      congrArg Complex.re (congrFun H j)
    change HasDerivWithinAt _ (evolution t (w.y t x) (w.grad t x) j) _ _
    rw [he]
    exact real_velocity (ht j)
  · apply Complex.ofReal_injective
    change (momentum (w.y t x) (w.grad t x):ℂ) = _
    rw [momentum_cast,hy',hv',Complex.ofReal_zero]
    exact hc
  · have H := current_cast t (w.y t x)
    rw [hy'] at H
    have he : current t (w.y t x) = (flux u (i,t) (x,p i)).re := congrArg Complex.re H
    change HasDerivWithinAt _ (current t (w.y t x)) _ _
    rw [he]
    exact (real_velocity hqt).add_const (c i)
  · have h₁ : HasDerivAt (Jets.onLine (Q (i,t)) (p i))
        (Jets.D (Jets.axis P) (Q (i,t)) (x,p i)).re x := Jets.line_deriv hqd
    change Jets.D (Jets.axis P) (Q (i,t)) (x,p i) = u (i,t) (x,p i) .p at hqs
    rw [hqs] at h₁
    exact h₁.add_const (c i)

end
end Tidal.LocalWave
