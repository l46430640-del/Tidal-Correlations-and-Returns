import Tidal.Percentile.Signal

open Set Filter Topology Real
namespace Tidal.Percentile
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory Letter
open scoped Classical ENNReal

variable {w v r d : ℝ} {X Y : ℕ → ℝ} {I : Finset ℕ} {σ τ : ℝ → ℂ}

def peak (I : Finset ℕ) (X Y : ℕ → ℝ) :=
  sSup {u | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, u = |overlap I X Y s t|}

theorem Result.peak (h : Result w r I X Y) :
    |Percentile.peak I X Y - (1-w)| ≤ r := by
  let E := {u | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, u = |overlap I X Y s t|}
  have hh : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have he : |overlap I X Y (1/2) (1/2)| ∈ E := ⟨_,hh,_,hh,rfl⟩
  have hu : ∀ x ∈ E, x ≤ 1-w+r := by
    rintro _ ⟨s,hs,t,ht,rfl⟩
    exact h.optimal s hs t ht
  have hl := (le_abs_self _).trans (le_csSup ⟨_,hu⟩ he)
  change |sSup E - (1-w)| ≤ r
  exact abs_le.mpr ⟨by linarith only [hl,(abs_le.mp h.median).1],
    by linarith only [csSup_le (show E.Nonempty from ⟨_,he⟩) hu]⟩

theorem Fits.shift (h : Fits w r I X Y) (hv : |w-v| ≤ d) : Fits v (r+d) I X Y := by
  intro s t
  refine (abs_sub_le _ (law w s t) _).trans (add_le_add (h s t) ?_)
  rw [show law w s t - law v s t = (w-v)*(cap s*cap t - min (cap s) (cap t)) by
    unfold law; ring,abs_mul]
  have hh := surplus _ _ (unit s) (unit t)
  exact (mul_le_of_le_one_right (abs_nonneg (w-v))
    (by rw [abs_le]; constructor <;> linarith only [hh.1,hh.2])).trans hv

theorem Signal.shift (h : Signal w r I σ τ) (hv : |w-v| ≤ d) : Signal v (r+d) I σ τ := by
  refine ⟨fun c e => (h.calibrated c e).shift hv,fun c e => ?_⟩
  obtain ⟨hx,hy,hz⟩ := h.sorted c e
  refine ⟨hx.shift hv,?_,fun s hs t ht => ?_⟩
  · rw [abs_le] at hy hv ⊢
    constructor <;> linarith
  linarith only [hz s hs t ht,(abs_le.mp hv).1]

open Timing

theorem stopping {ρ : ℝ} {D : Set ℝ} {N M : ℝ → ℕ}
    (hN : Tendsto (fun L => (N L:ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)))
    (hM : Tendsto (fun L => (M L:ℝ)/sL L) (allowed ρ D) (𝓝 (1/h))) :
    Tendsto (fun L => min (N L) (M L)) (allowed ρ D) atTop ∧
    Tendsto (fun L => weight (amplitude ρ L) (min (N L) (M L))) (allowed ρ D)
      (𝓝 (1-min ρ 1)) := by
  have h₀ := hpos
  have hl : Tendsto (fun L => (↑(min (N L) (M L)):ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)) := by
    have hv := hN.min hM
    rw [min_self] at hv
    apply hv.congr'
    filter_upwards [restricted_top.eventually (eventually_gt_atTop 0)] with L hh
    rw [Nat.cast_min,min_div_div_right hh.le]
  constructor
  · apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (hl.pos_mul_atTop (by positivity) restricted_top).congr'
    filter_upwards [restricted_top.eventually (eventually_gt_atTop 0)] with L hh
    exact div_mul_cancel₀ _ hh.ne'
  have hu : Tendsto (fun L => horizon (amplitude ρ L)/(min (N L) (M L):ℕ)) (allowed ρ D)
      (𝓝 ρ) := by
    have ht := hl.inv₀ (by positivity) |>.mul_const (ρ/h)
    rw [show (1/h)⁻¹ * (ρ/h) = ρ by field_simp] at ht
    apply ht.congr'
    filter_upwards [(eventually_gt_atTop (1:ℝ)).filter_mono
      (show allowed ρ D ≤ atTop from inf_le_left)] with L hh
    rw [horizon,scale_identity ρ hh,inv_div]
    ring
  rw [show 1-min ρ 1 = max (1-ρ) 0 by rw [← max_sub_sub_left,sub_self]]
  simpa only [weight_eq] using (hu.const_sub 1).max (tendsto_const_nhds (x := (0:ℝ)))

end
end Tidal.Percentile
