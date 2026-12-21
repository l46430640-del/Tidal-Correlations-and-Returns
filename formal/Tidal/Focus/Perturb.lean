import Tidal.Focus.Maximum
import Mathlib.Analysis.Calculus.ImplicitContDiff

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}
variable {U W Z Y : ℝ → V} {e j₀ : ℝ}

def increment (a e : ℝ) (U : ℝ → V) (F : Field) (p : ℝ × V) :=
  p.2 - integral (F.onPath p.2 * U p.1) - fixed (a+p.1*e)

theorem fixed_smooth : ContDiff ℝ ∞ fixed :=
  (ContinuousLinearMap.const ℝ unitInterval : ℝ →L[ℝ] V).contDiff

theorem implicit (hU : ContDiff ℝ ∞ U) (F : Field) (a e : ℝ) (x : V) :
    ∃ X : ℝ → V, X 0 = x ∧ ContDiffAt ℝ ∞ X 0 ∧
      ∀ᶠ l in 𝓝 (0:ℝ), increment a e U F (l,X l) = increment a e U F (0,x) := by
  let G := increment a e U F
  have hd : ContDiffAt ℝ ∞ G (0,x) := by
    have hg := F.smooth_path
    have hh := fixed_smooth
    unfold G increment
    fun_prop
  have hi : (fderiv ℝ G (0,x) ∘L ContinuousLinearMap.inr ℝ ℝ V).IsInvertible := by
    let A : Trajectory (ℝ →L[ℝ] ℝ) :=
      ⟨fun i => (F.dx.onPath x i*U 0 i) • ContinuousLinearMap.id ℝ ℝ,by fun_prop⟩
    obtain ⟨H,hH⟩ := Volterra.reverse A
    refine ⟨H,?_⟩
    rw [hH]
    apply ContinuousLinearMap.ext
    intro y
    let Z (t : ℝ) := x + t • y
    have hz : HasDerivAt Z y 0 := by
      simpa [Z] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
    have he : Z 0 = x := by simp [Z]
    have h₀ := (hd.differentiableAt (by simp)).hasFDerivAt
    have hh : HasDerivAt (fun t => G (0,Z t)) (fderiv ℝ G (0,x) (0,y)) 0 := by
      let q (t : ℝ) := ((0:ℝ),Z t)
      have hq : q 0 = (0,x) := by simp [q,he]
      rw [← hq] at h₀ ⊢
      exact h₀.comp_hasDerivAt 0 (show HasDerivAt q (0,y) 0 from
        (hasDerivAt_const _ (0:ℝ)).prodMk hz)
    have hu := (F.change hz).mul_const (U 0)
    rw [he] at hu
    have hr := (hz.sub ((Volterra.integral (E := ℝ)).hasFDerivAt.comp_hasDerivAt 0
      hu)).sub_const (fixed (a+0*e))
    have hm := hh.unique hr
    change y - integral (operator A y) = fderiv ℝ G (0,x) (0,y)
    rw [hm]
    congr 2
    ext i
    change F.dx.onPath x i*U 0 i*y i = F.dx.onPath x i*y i*U 0 i
    ring
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨_,hd.implicitFunction_apply_self hn hi,hd.contDiffAt_implicitFunction hn hi,
    hd.eventually_apply_implicitFunction hn hi⟩

end
end Tidal.Focus
