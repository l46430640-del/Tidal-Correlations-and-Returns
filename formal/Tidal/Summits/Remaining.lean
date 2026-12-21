import Tidal.Summits.Expansion

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}
open Duration
variable {o : Orbit} {F : ℝ → ℝ}


theorem bracket_log (ht : o.a ≤ t)
    (hu : u ∈ Icc (2/3*Surge.reserve o θ t) (8/3*Surge.reserve o θ t)) :
    0 < u ∧ |log u + expansion o θ t + log (o.h t)| ≤ 2 := by
  have hr := Surge.reserve_pos ht θ
  have hp := lt_of_lt_of_le (mul_pos (by norm_num) hr) hu.1
  have hv := div_pos hp hr
  have h1 := log_le_sub_one_of_pos hv
  have h2 := log_le_sub_one_of_pos (inv_pos.mpr hv)
  have hm := (div_le_iff₀ hr).mpr hu.2
  have hl : (u/Surge.reserve o θ t)⁻¹ ≤ 3/2 := by
    rw [inv_div,div_le_iff₀ hp]
    linarith only [hu.1]
  rw [log_inv] at h2
  have he : log (u/Surge.reserve o θ t) = log u+expansion o θ t+log (o.h t) := by
    rw [log_div hp.ne' hr.ne',Surge.reserve,log_div (lapse_pos ht θ).ne' (o.hpos ht).ne',
      expansion]
    ring
  refine ⟨hp,?_⟩
  rw [← he,abs_le]
  constructor <;> linarith only [hl,hm,h1,h2]

theorem correction (h : Tail o C) (ht : o.a ≤ t) (hτ : 0 < τ)
    (hu : u ∈ Icc (2/3*Surge.reserve o θ t) (8/3*Surge.reserve o θ t)) :
    |log (τ/u) - (expansion o θ t - log (expansion o θ t))| ≤
      18+|log τ|+12*|C|+6*log (log (o.T t)) := by
  obtain ⟨hp,hb⟩ := bracket_log ht hu
  rw [log_div hτ.ne' hp.ne',abs_le]
  obtain ⟨a₁,a₂⟩ := abs_le.mp hb
  obtain ⟨b₁,b₂⟩ := abs_le.mp (logs h ht θ)
  obtain ⟨c₁,c₂⟩ := abs_le.mp (density h ht)
  constructor <;> linarith only [a₁,a₂,b₁,b₂,c₁,c₂,neg_le_abs (log τ),le_abs_self (log τ)]

theorem elapsed (h : Tail o C) (hτ : 0 < τ)
    (hF : ∀ᶠ t in atTop, HasDerivAt F (lapse o t θ) t) :
    ∀ᶠ t in atTop, |log (τ/remaining F t) - (expansion o θ t - log (expansion o θ t))| ≤
      18+|log τ|+12*|C|+6*log (log (o.T t)) := by
  obtain ⟨v,hv⟩ := eventually_atTop.mp (hF.and (eventually_ge_atTop o.a))
  obtain ⟨_,hl,hb⟩ := Surge.lifetime (hv v le_rfl).2 (fun t ht => (hv t ht).1)
  filter_upwards [eventually_ge_atTop v] with t ht
  rw [remaining,hl.limUnder_eq]
  exact correction h (hv t ht).2 hτ (hb t ht)

end
end Tidal.Summits
