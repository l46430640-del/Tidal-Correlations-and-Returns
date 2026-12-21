import Tidal.Passage.Maximum
import Tidal.Passage.Size

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

variable {ι : Type} {l : Filter ι} {j : ι → ℕ} {f g : ι → ℝ} {q : ℝ}

theorem skew_pos (hq : 1 ≤ q) : 0 < skew q := by
  have hp := zero_lt_one.trans_le hq
  unfold skew; positivity

theorem vanish {g : ι → ℝ} (hg : Tendsto g l (𝓝 0)) (h : ∀ᶠ m in l, |f m| ≤ g m) :
    Tendsto f l (𝓝 0) :=
  (tendsto_zero_iff_abs_tendsto_zero _).mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (.of_forall fun _ => abs_nonneg _) h

theorem transfer {u v : ι → ℝ} (hg : Tendsto g l (𝓝 0)) (hv : Tendsto v l (𝓝 x))
    (h : ∀ᶠ m in l, |u m-v m| ≤ g m) : Tendsto u l (𝓝 x) := by
  have hz := (vanish (f := fun m => u m-v m) hg h).add hv
  simpa only [sub_add_cancel,zero_add] using hz

theorem ratio_limit (hq : 1 ≤ q) (h : Tendsto (fun m => Q a (j m)) l (𝓝 q)) :
    Tendsto (fun m => ratio a (j m)) l (𝓝 (skew q)) := by
  have hp := zero_lt_one.trans_le hq
  exact ((h.add (tendsto_const_nhds.div h hp.ne')).div_const 2).congr
    (fun m => skew_eq a (j m))

theorem local_limit (hj : Tendsto j l atTop) (hq : 1 ≤ q)
    (h : Tendsto (fun m => Q a (j m)) l (𝓝 q))
    (hs : ∀ᶠ m in l, Site a (j m) (f m)) :
    Tendsto (fun m => localRatio a.o (f m)) l (𝓝 (skew q)) := by
  have hv := ratio_limit hq h
  have he := (((vanishing a).comp hj).const_mul 3).mul hv
  rw [mul_zero,zero_mul] at he
  exact transfer he hv (hs.mono fun _ hm => hm.size_ratio)

theorem fraction_limit (hj : Tendsto j l atTop) (hs : ∀ᶠ m in l, Site a (j m) (f m)) :
    Tendsto (fun m => fraction a.o (f m)) l (𝓝 1) := by
  have he := ((vanishing a).comp hj).const_mul 3
  rw [mul_zero] at he
  exact transfer he tendsto_const_nhds (hs.mono fun _ hm => hm.fraction)

theorem invariant_limit (hj : Tendsto j l atTop) (hq : 1 ≤ q)
    (h : Tendsto (fun m => Q a (j m)) l (𝓝 q))
    (hs : ∀ᶠ m in l, Peak a (j m) (f m) (g m)) :
    Tendsto (fun m => normalized a.o (f m) (g m)) l (𝓝 (3/(4*skew q^3))) := by
  have hv := hs.mono fun _ hm => hm.toSite
  have hr := local_limit hj hq h hv
  have hp := skew_pos hq
  have hh := ((fraction_limit hj hv).const_mul 3).div ((hr.pow 3).const_mul 4)
    (by positivity)
  rw [mul_one] at hh
  exact hh.congr' (hs.mono fun _ hm => hm.scaled.symm)

theorem balance_limit (hj : Tendsto j l atTop) (hq : 1 ≤ q)
    (h : Tendsto (fun m => Q a (j m)) l (𝓝 q))
    (hs : ∀ᶠ m in l, Peak a (j m) (f m) (g m)) :
    Tendsto (fun m => Optics.balance (observation a.o (f m) (g m))) l (𝓝 (magnetic q)) := by
  have hv := ratio_limit hq h
  have he := (((vanishing a).comp hj).const_mul 28).mul (hv.pow 2)
  rw [mul_zero,zero_mul] at he
  have hp := zero_lt_one.trans_le hq
  have hc : ContinuousAt magnetic q := by unfold magnetic; fun_prop (disch := exact hp.ne')
  exact transfer he (hc.tendsto.comp h) (hs.mono fun _ hm => hm.normal)

end
end Tidal.Passage
