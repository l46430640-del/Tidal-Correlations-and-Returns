import Tidal.Horizon.Track
import Tidal.Horizon.Cone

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

theorem Timing.shift_cont (h : Timing A B τ σ) (r : ℝ → ℝ) (x : ℝ) :
    ContinuousOn (shift τ) (cone A B x r) :=
  (h.cont.comp continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk continuous_snd.continuousOn

theorem input_cont (h : Timing A B τ σ) (hg : Sol E P g)
    (hf : ContinuousOn f (cone A B x r)) : ContinuousOn (input g τ σ f) (cone A B x r) :=
  (h.rate.comp continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
    (((h.cont.comp continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk hf).prodMk
      ((smooth_D hg.smooth _).continuous.comp_continuousOn (h.shift_cont _ _)))

/-- The speed bound is needed only for the reference inside the cone.
It need only be continuous up to the initial edge. -/
theorem agreement (ht : Timing A B τ σ) (hr : Shrinks A B r c)
    (hg : Sol E P g) (hc : ContinuousOn f (cone A B x r))
    (hf : ∀ p ∈ cone A B x r, A < p.1 → tracks E τ σ f p)
    (hv : ∀ p ∈ cone A B x r, ∀ i, |σ p.1*E.V (point τ f p) i| ≤ c p.1)
    (h₀ : ∀ y, |y-x| ≤ r A → f (A,y) = g (τ A,y)) :
    EqOn f (g ∘ shift τ) (cone A B x r) := by
  have hh := hr.compact x
  have hz := hg.smooth.continuous.comp_continuousOn (ht.shift_cont r x)
  have hs := (hh.image_of_continuousOn (input_cont ht hg hc)).union
    (hh.image_of_continuousOn (input_cont ht hg hz))
  obtain ⟨L,hL⟩ := (smooth E).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  suffices he : EqOn (f - g ∘ shift τ) 0 (cone A B x r) from
    fun _ hp => sub_eq_zero.mp (he hp)
  apply vanishes (L := L) hh (hc.sub hz)
  rintro ⟨s,y⟩ hp hn i
  have ha : A < s := by
    rcases hp.1.1.eq_or_lt with he|he
    · change A = s at he
      subst s
      exact (hn (sub_eq_zero.mpr (h₀ y hp.2))).elim
    exact he
  obtain ⟨z,he,hi,hd⟩ := hr.inward hp ha (hv _ hp i)
  refine ⟨z,_,he,hi,cancel (hf _ hp ha) hg (ht.deriv _ hp.1) i he hd,?_⟩
  have hl := hL.norm_sub_le (Or.inl (mem_image_of_mem _ hp)) (Or.inr (mem_image_of_mem _ hp))
  have hb : ‖input g τ σ f (s,y)-input g τ σ (g ∘ shift τ) (s,y)‖ =
      ‖(f-g ∘ shift τ) (s,y)‖ := by simp [input,point,Prod.norm_def]
  rw [hb] at hl
  exact (norm_le_pi_norm _ i).trans hl

theorem compare (ht : Timing A B τ σ) (hr : Shrinks A B r c)
    {P' : ℝ} (hf : Sol E P' f) (hg : Sol E P g)
    (hv : ∀ p ∈ cone A B x r, ∀ i, |σ p.1*E.V (data f (shift τ p)) i| ≤ c p.1)
    (h₀ : ∀ y, |y-x| ≤ r A → f (τ A,y) = g (τ A,y)) :
    EqOn (f ∘ shift τ) (g ∘ shift τ) (cone A B x r) :=
  agreement ht hr hg (hf.smooth.continuous.comp_continuousOn (ht.shift_cont _ _))
    (fun _ hp _ => follows hf (ht.deriv _ hp.1)) hv h₀

end
end Tidal.Horizon
