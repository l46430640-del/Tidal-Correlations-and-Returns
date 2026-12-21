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
open Collar (Piece)

theorem rim (h : Branch P g) (hd : 0 < d) (hx : x ∉ Ioo (d/8) (P-d/8))
    (w : Turn.State) (E : ℝ) :
    (patch g E P d w).Germ (g.record E) x := by
  rw [h.seed]
  have he : shear g E P d w =ᶠ[𝓝 x] fun _ => g.q (0,0) :=
    (exterior hd hx).mono fun _ hy => by simp [shear,hy.1]
  filter_upwards [eventually_eventually_nhds.mpr he,exterior hd hx] with y hy hu
  change shear g E P d w =ᶠ[𝓝 y] fun _ => g.q (0,0) at hy
  exact ⟨fun j => by cases j <;> simp [patch,seed,hu.1,hu.2,hy.deriv_eq,exp_log (positive ..)],
    by simp [patch,seed,hu.2],hy.self_of_nhds⟩

theorem unchanged (h : Branch P g) (E P' d : ℝ) :
    patch g E P' d (origin g E) = g.record E := by
  have hz : delta g E (origin g E) = 0 := by
    simp [delta,origin,log_twist]
  have hh : shear g E P' d (origin g E) = fun _ => g.q (0,0) := by
    funext x
    simp [shear,origin,integral]
  have hw : momentum g E / density g E = velocity g E := by
    rw [momentum,mul_div_cancel_left₀ _ (positive ..).ne']
  rw [h.seed]
  refine Piece.ext fun x => ⟨fun j => ?_,?_,congrFun hh x⟩
  · cases j
    · simp [patch,seed,hz]
    · simp [patch,seed,origin,exp_log (positive ..),hw]
    · simp [patch,seed,origin,exp_log (positive ..)]
    · rfl
    simp [patch,seed,hh]
  simp [patch,seed,hz]

open Regularity

def Accurate (k : ℕ) (ε E P : ℝ) (u : Piece) (g : World) :=
  ∀ x ∈ Ico 0 P, ∀ i : Index, ∀ j ≤ k,
    |iteratedDeriv j ((fun y => slice E u y i) - Regularity.trace (full g) E i) x| ≤ ε

theorem approach {α : Type*} {l : Filter α} {w : α → Turn.State} (h : Branch P g)
    (ht : Tendsto w l (𝓝 (origin g E))) (hε : 0 < ε) (k : ℕ) (d : ℝ) :
    ∀ᶠ i in l, Accurate k ε E P (patch g E P d (w i)) g := by
  have hh (i : Index) := joint_derivatives (contDiff_pi.mp ((vary g E P d).slice E) i)
    ht (isCompact_Icc (a := 0) (b := P)) hε k
  filter_upwards [eventually_all.mpr hh] with n hn x hx i j hj
  have h₀ : Regularity.trace (full g) E i = fun y => slice E (patch g E P d (origin g E)) y i := by
    rw [unchanged h]
    exact funext fun y => congrFun (through (h.toSolution.through E) y) i
  rw [h₀]
  exact hn i x (Ico_subset_Icc_self hx) j hj

end
end Tidal.Insertion
