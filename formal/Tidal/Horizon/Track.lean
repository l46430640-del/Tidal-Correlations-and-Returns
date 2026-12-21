import Tidal.Horizon.Maximum

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Horizon
noncomputable section
open scoped NNReal

open Real Weaver
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {A B a b t s x y w z v P L : ℝ} {p : Point}
  {K : Set Point} {D : Point → ι → ℝ} {r c τ σ l : ℝ → ℝ}
open Stability hiding Point
variable {E : Stability.System ι} {f g : Point → Vec ι}

def shift (τ : ℝ → ℝ) (p : Point) : Point := (τ p.1,p.2)

def point (τ : ℝ → ℝ) (f : Point → Vec ι) (p : Point) : Basis ι := (τ p.1,f p)

def tracks (E : Stability.System ι) (τ σ : ℝ → ℝ) (f : Point → Vec ι) (p : Point) :=
  ∀ (i : ι) (z : ℝ → ℝ), z p.1 = p.2 →
    HasDerivAt z (σ p.1*E.V (point τ f p) i) p.1 →
    HasDerivAt (fun t => f (t,z t) i) (σ p.1*E.F (point τ f p) i) p.1

structure Timing (A B : ℝ) (τ σ : ℝ → ℝ) : Prop where
  rate : ContinuousOn σ (Icc A B)
  deriv : ∀ t ∈ Icc A B, HasDerivAt τ (σ t) t

theorem Timing.cont (h : Timing A B τ σ) : ContinuousOn τ (Icc A B) :=
  fun s hs => (h.deriv s hs).continuousAt.continuousWithinAt

theorem path (hg : Sol E P g) (ht : HasDerivAt τ (σ p.1) p.1)
    (hz : l p.1 = p.2) (hd : HasDerivAt l v p.1) (i : ι) :
    HasDerivAt (fun t => g (τ t,l t) i)
      (σ p.1*E.F (data g (shift τ p)) i +
        (v-σ p.1*E.V (data g (shift τ p)) i)*X g (shift τ p) i) p.1 := by
  have he := Weaver.motion (p := shift τ p)
    ((contDiff_pi.mp hg.smooth i).differentiable (by simp) _) ht hd (by simp [shift,hz])
  change HasDerivAt _ (σ p.1*T g (shift τ p) i+v*X g (shift τ p) i) _ at he
  rw [hg.flow] at he
  apply he.congr_deriv
  simp only [Pi.sub_apply,Pi.mul_apply]
  ring

theorem follows (hg : Sol E P g) (ht : HasDerivAt τ (σ p.1) p.1) :
    tracks E τ σ (g ∘ shift τ) p := by
  intro i z hz hd
  apply (path hg ht hz hd i).congr_deriv
  simp [data,point,shift]

abbrev Input (ι : Type) := ℝ × Basis ι × Vec ι

def input (g : Point → Vec ι) (τ σ : ℝ → ℝ) (f : Point → Vec ι) (p : Point) : Input ι :=
  (σ p.1,point τ f p,X g (shift τ p))

def evaluate (E : Stability.System ι) (x : Input ι) := x.1 • source E x.2

theorem smooth (E : Stability.System ι) : ContDiff ℝ 1 (evaluate E) :=
  contDiff_fst.smul ((smooth_source E).comp contDiff_snd)

theorem cancel (hf : tracks E τ σ f p) (hg : Sol E P g) (ht : HasDerivAt τ (σ p.1) p.1)
    (i : ι) (hz : l p.1 = p.2) (hd : HasDerivAt l (σ p.1*E.V (point τ f p) i) p.1) :
    HasDerivAt (fun s => (f - g ∘ shift τ) (s,l s) i)
      ((evaluate E (input g τ σ f p)-evaluate E (input g τ σ (g ∘ shift τ) p)) i) p.1 := by
  apply ((hf i l hz hd).sub (path hg ht hz hd i)).congr_deriv
  simp only [evaluate,input,source,point,shift,data,Function.comp_apply,Pi.sub_apply,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

end
end Tidal.Horizon
