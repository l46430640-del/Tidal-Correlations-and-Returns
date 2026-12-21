import Tidal.Strip.Log

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {s : Scale α} {u v : α → X → ℂ} {a : α → ℝ} {δ : ℝ}

def signAt (u : α → X → ℂ) (i : α) : ℝ :=
  if 0 < (u i 0).re then 1 else -1

def orient (u : α → X → ℂ) (i : α) (x : X) := (signAt u i:ℂ) * u i x
def logAbs (u : α → X → ℂ) (i : α) (x : X) := Complex.log (orient u i x)

omit [NormedSpace ℂ X] in
theorem orient_norm (u : α → X → ℂ) (i : α) (x : X) : ‖orient u i x‖ = ‖u i x‖ := by
  unfold orient signAt
  split <;> simp

omit [NormedSpace ℂ X] in
theorem orient_square (u : α → X → ℂ) (i : α) (x : X) :
    orient u i x ^ 2 = u i x ^ 2 := by
  unfold orient signAt
  split <;> simp

theorem Datum.center (h : Datum s R u) : ∀ᶠ i in s.l, (u i 0).im = 0 :=
  (Scale.zero_mem h.real).mono fun _ hz => hz R.zero_mem

theorem Datum.orient (h : Datum s R u) : Datum s R (Strip.orient u) := by
  have hb : Bounds.Bounded s (signAt u) := by
    apply (Bounds.Bounded.const s (1:ℝ)).mono
    filter_upwards with i
    unfold signAt
    split <;> simp
  exact (Datum.fixed hb).mul h

theorem Datum.logAbs (h : Datum s R u) (hu : Away s (fun i => u i 0)) :
    Datum s R (Strip.logAbs u) := by
  apply h.orient.log (hu.mono (.of_forall fun _ => (orient_norm _ _ _).symm.le))
  filter_upwards [h.center,hu.ne] with i hr hn
  have hne : (u i 0).re ≠ 0 := fun he => hn (Complex.ext he hr)
  unfold Strip.orient signAt
  split <;> simp <;> grind

theorem Datum.exp_logAbs (h : Datum s R u) (hu : Away s (fun i => u i 0)) :
    ∀ᶠ z in (s.space X).l, Complex.exp (Strip.logAbs u z.1 z.2) = Strip.orient u z.1 z.2 := by
  filter_upwards [(h.tame.apart hu).ne] with z hn
  exact Complex.exp_log (norm_ne_zero_iff.mp (by rw [orient_norm]; exact norm_ne_zero_iff.mpr hn))

omit [NormedSpace ℂ X] in
theorem logAbs_small (hb : Bounds.Bounded s (fun i => u i 0))
    (hu : Away s (fun i => u i 0)) (ha : Late s a) (hd : 0 < δ) :
    ∀ᶠ i in s.l, |(logAbs u i 0).re| ≤ δ * a i := by
  filter_upwards [hb.subexp ha hd,hu.subexp ha hd] with i h₁ h₂
  rw [logAbs,Complex.log_re,orient_norm,abs_le,← neg_mul]
  have hp := Real.exp_pos (-δ * a i)
  exact ⟨(Real.log_exp _).symm.le.trans (Real.log_le_log hp h₂),
    (Real.log_le_log (hp.trans_le h₂) h₁).trans (Real.log_exp _).le⟩

theorem Datum.inverse (h : Datum s R u) (hu : Away s (fun i => u i 0)) :
    Datum s R (fun i x => (u i x)⁻¹) :=
  ⟨h.tame.inv hu,h.real.mono fun _ he hr => by simp [Complex.inv_im,he hr]⟩

theorem Datum.power (h : Datum s R u) (m : ℕ) :
    Datum s R (fun i x => (u i x)^m) := by
  induction m with
  | zero => simp only [pow_zero]; exact Datum.const rfl
  | succ m ih => simp only [pow_succ]; exact ih.mul h

theorem Datum.scale (h : Datum s R u) {c : ℂ} (hc : c.im = 0) :
    Datum s R (fun i x => u i x / c) := by
  simpa only [div_eq_mul_inv] using h.mul
    (Datum.const (c := c⁻¹) (by simp [Complex.inv_im,hc]))

end
end Tidal.Strip
