import Tidal.Critical.Attain

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

open Cost
variable {D : ℝ → Guard.Reports} {P : ℝ → Mat}

def Worst (D : ℝ → Guard.Reports) (M : Mat) (P : ℝ → Mat) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), (D s).Worst M (P s) (1-s)

theorem small : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ 1-s ∈ Ico (0:ℝ) 1 := by
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [hu,(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with s hs ht using ⟨hs,sub_nonneg.mpr ht.le,sub_lt_self _ hs⟩

variable (h : Ray M V t) (w : Worst D M P)
include h w

theorem high : Tendsto (fun s => ‖special (P s)‖) (𝓝[>] 0) atTop := by
  apply Filter.tendsto_atTop.2
  intro B
  filter_upwards [small,w,h.peak.eventually (eventually_ge_atTop (B+2*‖special M‖))]
    with s hs hw he
  obtain ⟨ht,hd,_⟩ := h.path s ⟨hs.1,by linarith only [hs.2.1]⟩
  have hh := hw.2.2.2 _ ((D s).tides _ ht) hd.le
  linarith only [he,hh,norm_le_norm_sub_add (special (along V t s)) (special M),
    norm_sub_le (special (P s)) (special M)]

theorem converges : Tendsto P (𝓝[>] 0) (𝓝 V) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := (1-‖t‖)*ε^2
  have hp : 0 < d := mul_pos (sub_pos.mpr h.slope) (by positivity)
  let A := weight M+clearance M
  filter_upwards [small,w,(high h w).eventually (eventually_gt_atTop (6*(A^3)^2/d^3))]
    with s hs hw hh
  have hc := hw.2.1.trans (mul_le_of_le_one_left (clearance_nonneg _) hs.2.2.le)
  have ha : weight (P s) ≤ A := by
    unfold A
    rw [Precision.frobenius,Precision.frobenius]
    rw [Precision.frobenius] at hc
    exact (norm_le_norm_add_norm_sub ..).trans (add_le_add le_rfl hc)
  rw [dist_eq_norm,← Precision.frobenius]
  by_contra! hn
  have hd : d ≤ ‖invariant (P s)‖ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hn 2)
      (sub_nonneg.mpr h.slope.le)).trans ((h.near hc).trans
        (mul_le_of_le_one_left (norm_nonneg _) h.slope.le))
  have hb := (cubic_bound (P s)).trans (pow_le_pow_left₀ (sqrt_nonneg _) ha 3)
  apply hh.not_ge
  rw [special,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_ofNat]
  change 6*‖Matrix.trace (P s^3)‖^2/‖invariant (P s)‖^3 ≤ _
  gcongr

end
end Tidal.Critical
