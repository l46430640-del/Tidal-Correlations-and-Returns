import Tidal.Focus.Fields
import Tidal.Focus.Estimates

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical


open Weaver
/-- On the cover of the cylinder, use unit time on the strip.
The base metric is -N²dt²+B²dx², C=N/B. -/
structure Strip where
  N : Field
  C : Field
  B : Field
  h : Field
  a : Field
  pos : ∀ z, 0 < N z
  width : ∀ z, 0 < B z
  scale : ∀ z, B z * C z = N z
  rate : ∀ z, B.dt z = h z * B z
  side : ∀ z, N.dx z = a z * B z

namespace Strip
variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}

theorem change (s : Strip) (p : Point) :
    s.B.dx p*s.C p+s.B p*s.C.dx p = s.a p*s.B p := by
  have hd := (angular (s.B.smooth.differentiable (by simp) p)).mul
    (angular (s.C.smooth.differentiable (by simp) p))
  rw [← s.side p]
  apply hd.unique
  exact (angular (s.N.smooth.differentiable (by simp) p)).congr_of_eventuallyEq
    (.of_forall fun x => s.scale (p.1,x))

structure Period (s : Strip) (P : ℝ) : Prop where
  positive : 0 < P
  speed : ∀ t, Function.Periodic (fun x => s.C (t,x)) P
  lapse : ∀ t, Function.Periodic (fun x => s.N (t,x)) P

def length (s : Strip) (x v : V) := total (s.N.onPath x*v)

structure Trip (s : Strip) (x u v : V) : Prop where
  disk : ∀ i, (u i)^2 + (v i)^2 ≤ 1
  travel : Rate x (s.C.onPath x * u)

theorem Trip.first (h : s.Trip x u v) : Bound u 1 := by
  intro t
  rw [abs_le]
  constructor <;> nlinarith only [h.disk t,sq_nonneg (v t),sq_nonneg (u t-1),sq_nonneg (u t+1)]

theorem Trip.second (h : s.Trip x u v) : Bound v 1 := by
  intro t
  rw [abs_le]
  constructor <;> nlinarith only [h.disk t,sq_nonneg (u t),sq_nonneg (v t-1),sq_nonneg (v t+1)]

theorem Period.move (hp : s.Period P) (h : s.Trip x u v) :
    ∃ y, s.Trip y u v ∧ y 0 ∈ Icc 0 P ∧ s.length y v = s.length x v := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hp.positive (x 0) 0
  let y := x - fixed (m • P)
  have he : s.N.onPath y = s.N.onPath x :=
    ContinuousMap.ext fun t => (hp.lapse t).sub_zsmul_eq ..
  refine ⟨y,⟨h.disk,(h.travel.sub (constant (m • P))).eq ?_⟩,?_,by rw [length,he]; rfl⟩
  · intro t
    have hc : s.C.onPath y t = s.C.onPath x t := (hp.speed t).sub_zsmul_eq ..
    rw [sub_zero,ContinuousMap.mul_apply,ContinuousMap.mul_apply,hc]
  exact Ico_subset_Icc_self (by simpa [y] using hm)

theorem Period.bound (hp : s.Period P) : ∃ k ≥ (0:ℝ), ∀ x : V, Bound (s.C.onPath x) k := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := 1) |>.prod
    (isCompact_Icc (a := 0) (b := P))).exists_bound_of_continuousOn s.C.smooth.continuous.continuousOn
  refine ⟨max 0 M,le_max_left ..,fun x i => ?_⟩
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hp.positive (x i) 0
  have hh := hM (i,x i - m • P) ⟨i.2,Ico_subset_Icc_self (by simpa using hm)⟩
  have he : s.C (i,x i - m • P) = s.C (i,x i) := (hp.speed i).sub_zsmul_eq ..
  rw [he,Real.norm_eq_abs] at hh
  exact hh.trans (le_max_right ..)
end Strip

end
end Tidal.Focus
