import Tidal.Insertion.Rim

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
open Regularity

theorem local_close (hp : 0 < P) (hg : Solution P g) (hG : Solution P G)
    (h : ∀ x ∈ Ico 0 P, ∀ i, ∀ j ≤ k,
      |iteratedDeriv j (trace (full G) E i-trace (full g) E i) x| ≤ ε) :
    Close k E ε (full G) (full g) := by
  intro x i j hj
  let f := trace (full G) E i - trace (full g) E i
  have hw : (fun x => f (x+P)) = f :=
    funext fun y => congrArg₂ (· - ·) (congrFun (periodic hG E y) i)
      (congrFun (periodic hg E y) i)
  have ht := iteratedDeriv_comp_add_const j f P
  rw [hw] at ht
  have hy : Function.Periodic (iteratedDeriv j f) P := fun y => congrFun ht.symm y
  obtain ⟨y,hy',hy''⟩ := hy.exists_mem_Ico hp x 0
  change |iteratedDeriv j f x| ≤ ε
  rw [hy'']
  exact h y (by simpa using hy') i j hj

theorem trace_germ (h : (G.record E).Germ u x) (hG : Solution P G) (i : Index) :
    trace (full G) E i =ᶠ[𝓝 x] fun y => slice E u y i :=
  (eventually_eventually_nhds.mpr h).mono fun y hy =>
    congrFun ((through (hG.through E) y).trans (germ hy _)) i

theorem plus {L' : ℝ} (hp : 0 < P) (hg : Solution P g) (hG : Solution P G)
    (hW : Solution L W) {V : World} (hV : Solution L' V)
    (he : Accurate k ε E P u g) (hd : 0 ≤ d) (hc : Close k E d (full V) (full W))
    (hn : ∀ x ∈ Ico 0 P, (G.record E).Germ u x ∨
      (G.record E).Germ (V.record E) x ∧ (W.record E).Germ u x) :
    Close k E (d+ε) (full G) (full g) := by
  apply local_close hp hg hG
  intro x hx i j hj
  rcases hn x hx with ht|⟨ht,hu⟩
  · rw [((trace_germ ht hG i).sub (Filter.EventuallyEq.refl _ (trace (full g) E i))).iteratedDeriv_eq]
    exact (he x hx _ j hj).trans (le_add_of_nonneg_left hd)
  have hh : trace (full G) E i =ᶠ[𝓝 x] trace (full V) E i :=
    (trace_germ ht hG i).trans (trace_germ (Collar.Piece.germ _ _) hV i).symm
  have hw : |iteratedDeriv j (trace (full W) E i-trace (full g) E i) x| ≤ ε := by
    rw [((trace_germ hu hW i).sub (Filter.EventuallyEq.refl _ (trace (full g) E i))).iteratedDeriv_eq]
    exact he x hx _ _ hj
  have hs {Q R : ℝ} {X Y : World} (hX : Solution Q X) (hY : Solution R Y) :
      ContDiffAt ℝ j (trace (full X) E i - trace (full Y) E i) x := by
    have sm {Q : ℝ} {X : World} (h : Solution Q X) :
        ContDiff ℝ ∞ (trace (full X) E i) :=
      (contDiff_pi.mp (sol h).smooth i).comp (contDiff_const.prodMk contDiff_id)
    exact Takeoff.grade ((sm hX).sub (sm hY)).contDiffAt _
  rw [(hh.sub (Filter.EventuallyEq.refl _ (trace (full g) E i))).iteratedDeriv_eq,
    ← sub_add_sub_cancel _ (trace (full W) E i),iteratedDeriv_add (hs hV hW) (hs hW hg)]
  exact (abs_add_le ..).trans (add_le_add (hc _ _ _ hj) hw)

end
end Tidal.Insertion
