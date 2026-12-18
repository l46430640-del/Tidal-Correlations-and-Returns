import Tidal.Stability.Tensor

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain Tidal.Frame
open scoped Classical ContDiff

/-! A readout on the prolonged state, valid at arbitrary twist. -/

def point (v : Test) := Vacuum.full
  (w (base v)) (u (base v)) (y (base v)) (z (base v)) (twist (base v))
  (scaled w v) (scaled u v) (scaled y v) (scaled z v)

def lapse (v : Test) := component ⟨1,0,0,0⟩ Axis.O (base v)

def output (K : ℝ) (i j k l : Axis) (v : Test) :=
  K^2 * Frame.curvature (point v) i j k l / lapse v^2

theorem polars : ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ z := by
  unfold w u y z
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩

variable {g : Weaver.Metric} (s : Weaver.Cylinder g) (p : Point)
include s

theorem point_eq : point (test g p) = Vacuum.jet g (Weaver.radius p) := by
  obtain ⟨hw,hu,hy,hz⟩ := polars
  unfold point
  have hp := Weaver.radius_pos p
  rw [scaled_eq s hw (α := g.w) (fun q => (decode g q).1) p (s.smooth_w hp),
    scaled_eq s hu (α := g.u) (fun q => (decode g q).2.1) p (s.smooth_u hp),
    scaled_eq s hy (α := g.y) (fun q => (decode g q).2.2.1) p (s.smooth_y hp),
    scaled_eq s hz (α := g.z) (fun q => (decode g q).2.2.2) p (s.smooth_z hp),
    show base (test g p) = data (Weaver.plane g) p from rfl,
    (decode g p).1,(decode g p).2.1,(decode g p).2.2.1,(decode g p).2.2.2,twist_eq s]
  rfl

theorem lapse_eq : lapse (test g p) = Vacuum.N g (Weaver.radius p) :=
  (component_eq s ⟨1,0,0,0⟩ Axis.O p).trans (mul_one _)

theorem output_eq {K : ℝ} (hk : 0 < K) (i j k l : Axis) :
    output K i j k l (test g p) =
      Symmetry.tensor (Symmetry.withTwist g K) K (Weaver.radius p) i j k l := by
  rw [Symmetry.dilation hk s (Weaver.radius_pos p),output,point_eq s,lapse_eq s]

theorem smooth_output (K : ℝ) (i j k l : Axis) : At (test g p) (output K i j k l) := by
  obtain ⟨hw,hu,hy,hz⟩ := polars
  have hp := Weaver.radius_pos p
  have hn : lapse (test g p) ≠ 0 := (lapse_eq s p).symm ▸ (Vacuum.Npos g hp).ne'
  have hd : At (test g p) lapse :=
    (component_smooth s ⟨1,0,0,0⟩ Axis.O p).comp (test g p) (smooth_base (ι := Fin 10)).contDiffAt
  have hφ : ContDiffAt ℝ ∞ twist (data (Weaver.plane g) p) := by
    unfold twist
    have h : (data (Weaver.plane g) p).2 1 ≠ 0 := (s.positive hp).2.1.ne'
    fun_prop (disch := exact h)
  have hh : At (test g p) (fun v => Frame.curvature (point v) i j k l) :=
    smooth_tensor (p := test g p) (w := w ∘ base) (u := u ∘ base) (y := y ∘ base)
      (z := z ∘ base) (D := twist ∘ base) (a := scaled w) (b := scaled u) (c := scaled y)
      (d := scaled z) (hw.comp smooth_base).contDiffAt (hu.comp smooth_base).contDiffAt
      (hy.comp smooth_base).contDiffAt (hz.comp smooth_base).contDiffAt
      (hφ.comp (test g p) smooth_base.contDiffAt)
      (smooth_scaled hw).contDiffAt (smooth_scaled hu).contDiffAt
      (smooth_scaled hy).contDiffAt (smooth_scaled hz).contDiffAt i j k l
  exact ((contDiffAt_const (c := K^2)).mul hh).div (hd.pow 2) (pow_ne_zero _ hn)

omit s p in
theorem same_curvature {u : Flux.Base} {c l r ε K : ℝ} (a b : Vacuum.World u c l r ε)
    (hk : 0 < K) (p : Point) (hp : 0 < p.1) (i j k m : Axis) :
    Symmetry.tensor (Symmetry.withTwist a.g K) K p i j k m =
      Symmetry.tensor (Symmetry.withTwist b.g K) K p i j k m := by
  have he : Weaver.radius (-log p.1,p.2) = p := by simp [Weaver.radius,exp_log hp]
  rw [← he,← output_eq a.regular _ hk,← output_eq b.regular _ hk,test,test,same a b]

omit s p in
theorem curvature {u : Flux.Base} {c l r K : ℝ} (a : ∀ ε, Vacuum.World u c l r ε)
    (hr : 0 < r) (hk : 0 < K) (i j k m : Axis) :
    Regular (fun ε p => Symmetry.tensor (Symmetry.withTwist (a ε).g K) K
      (Weaver.radius p) i j k m) := by
  have h := ((curve hr a).extend (0,1)).observable (F := output K i j k m)
    (fun ε p => smooth_output (a ε).regular p K i j k m)
  have he : (fun ε => output K i j k m ∘ data (jet (0,1) (Weaver.plane (a ε).g))) =
      fun ε p => Symmetry.tensor (Symmetry.withTwist (a ε).g K) K (Weaver.radius p) i j k m :=
    funext fun ε => funext fun p => output_eq (a ε).regular p hk i j k m
  rw [he] at h
  exact h

end
end Tidal.Stability
