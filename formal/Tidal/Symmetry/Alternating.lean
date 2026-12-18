import Tidal.Symmetry.Homothety

open Set Filter Topology Real
namespace Tidal.Symmetry
noncomputable section
open Tidal.Frame Tidal.Vacuum Tidal.Weaver
open Axis
open scoped ContDiff Classical

/-! Expand a curvature contraction on four arbitrary vectors in the
six bivectors used by a tidal measurement. The two antisymmetries
are derived from the connection, before using the vacuum equations. -/

open Boost
def lower (d : Jet) (i j k l : Axis) := Frame.sign l * curvature d i j k l

theorem first (d : Jet) (i j k l : Axis) : lower d j i k l = -lower d i j k l := by
  have h (m : Axis) : bracket d.u j i m = -bracket d.u i j m := by
    rw [← torsion,← torsion]
    ring
  simp only [lower,curvature,h,contract]
  ring

private theorem parallel (d : Jet) (i j k l : Axis) :
    Frame.sign l * derivative d i j k l + Frame.sign k * derivative d i j l k = 0 := by
  cases i
  · exact Frame.metric d.t _ _ _
  · simp [derivative]
  · simp [derivative]
  exact Frame.metric d.b _ _ _

private theorem commutator (u : Rates) (i j k l m : Axis) :
    Frame.sign l * (gamma u j k m*gamma u i m l-gamma u i k m*gamma u j m l-
      bracket u i j m*gamma u m k l) +
    Frame.sign k * (gamma u j l m*gamma u i m k-gamma u i l m*gamma u j m k-
      bracket u i j m*gamma u m l k) = 0 := by
  linear_combination gamma u j k m * Frame.metric u i m l - gamma u i k m * Frame.metric u j m l +
    gamma u j l m * Frame.metric u i m k - gamma u i l m * Frame.metric u j m k -
    bracket u i j m * Frame.metric u m k l

theorem last (d : Jet) (i j k l : Axis) : lower d i j l k = -lower d i j k l := by
  simp only [lower,curvature,contract]
  linear_combination parallel d i j k l - parallel d j i k l +
    commutator d.u i j k l O + commutator d.u i j k l Axis.X +
    commutator d.u i j k l Y + commutator d.u i j k l B

def pair (x y : Four) (f : Axis → Axis → ℝ) :=
  contract fun i => contract fun j => x i*y j*f i j

theorem exterior (x y : Four) {f : Axis → Axis → ℝ} (h : ∀ i j, f i j = -f j i) :
    pair x y f = ∑ i, ((wedge x y i).re * f (space i) O +
      (wedge x y i).im * f (plus i) (minus i)) := by
  have he (i) : f i i = 0 := by linarith [h i i]
  simp [pair,contract,he,h O Axis.X,h O Y,h O B,h Y Axis.X,h B Y,h Axis.X B,
    Fin.sum_univ_three,wedge,space,plus,minus]
  ring

def applyFour (R : Axis → Axis → Axis → Axis → ℝ) (p q r s : Four) :=
  pair p q (fun i j => pair s r (fun l k => R i j k l))

theorem wedge_formula (d : Jet) (p q r s : Four) :
    applyFour (lower d) p q r s = tidal d p q r s := by
  have h (i j) : pair s r (fun l k => lower d j i k l) =
      -pair s r (fun l k => lower d i j k l) := by
    simp only [pair,contract,first d i j]
    ring
  have hh (i j) := exterior s r (f := fun l k => lower d i j k l) (fun l k => last d i j l k)
  rw [applyFour,exterior p q (fun i j => h j i)]
  simp only [hh,Finset.mul_sum,← Finset.sum_add_distrib,tidal]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hs : Frame.sign (space j) = 1 := by fin_cases j <;> rfl
  have hp : Frame.sign (plus j) = 1 := by fin_cases j <;> rfl
  simp only [lower,hs,hp,Boost.block]
  ring

theorem factor (a : ℝ) (R : Axis → Axis → Axis → Axis → ℝ) (p q r s : Four) :
    applyFour (fun i j k l => a*R i j k l) p q r s = a*applyFour R p q r s := by
  have h (x y : Four) (f : Axis → Axis → ℝ) :
      pair x y (fun i j => a*f i j) = a*pair x y f := by
    unfold pair
    simp only [contract]
    ring
  simp only [applyFour,h]

theorem component {g : Weaver.Metric} (s : Cylinder g) {K : ℝ} (hk : 0 < K) {v : Point}
    (hv : 0 < v.1) (p q r t : Four) :
    applyFour (fun i j k l => Frame.sign l * tensor (withTwist g K) K v i j k l) p q r t =
      (K^2/(N g v)^2)*tidal (jet g v) p q r t := by
  rw [← wedge_formula,← factor]
  suffices h : (fun i j k l => Frame.sign l * tensor (withTwist g K) K v i j k l) =
      (fun i j k l => K^2/(N g v)^2 * lower (jet g v) i j k l) by rw [h]
  funext i j k l
  rw [dilation hk s hv,lower]
  ring

end
end Tidal.Symmetry
