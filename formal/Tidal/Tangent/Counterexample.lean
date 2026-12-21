import Tidal.Tangent.Dichotomy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

theorem missing {D : ℝ → Guard.Reports} {P : ℝ → Mat}
    (h : Ray M V t) (he : special M ≠ 0) (hf : Critical.third V = 0) (w : Worst D M P) :
    Tendsto (fun s => (‖special (P s)-special M‖/‖special M‖)/Guard.gain (1-s))
      (𝓝[>] 0) (𝓝 0) := by
  have hh := Critical.relative h w he
  rw [hf,norm_zero,zero_div,zero_pow (by decide : 2 ≠ 0)] at hh
  have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu := hh.div ((hz.pow 3).const_sub 1) (by norm_num)
  rw [zero_div] at hu
  apply hu.congr'
  filter_upwards [Critical.small] with s hs
  change s^3*_/ (1-s^3) = _
  rw [Guard.gain,sub_sub_cancel,div_sub_one (pow_pos hs.1 3).ne',div_div_eq_mul_div,mul_comm]

/-- Height alone cannot imply the physical amplification law, even
with the two linear tidal constraints imposed exactly. -/
theorem counterexample (B : ℝ) :
    ∃ M : Mat, Tide M ∧ B < ‖special M‖ ∧
      ∀ (D : ℝ → Guard.Reports), ∃ P : ℝ → Mat, Worst D M P ∧
        Tendsto (fun s => (‖special (P s)-special M‖/‖special M‖)/Guard.gain (1-s))
          (𝓝[>] 0) (𝓝 0) := by
  have hu : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo (0:ℝ) 1 :=
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x,hx,he⟩ := (hu.and (arbitrarily_high.eventually (eventually_lt_atBot (-B)))).exists
  obtain ⟨hp,h,h₀,hf⟩ := example_ray hx
  have hn : special (family x) ≠ 0 := fun hh => by simp [hh] at h₀
  refine ⟨_,hp,?_,fun D => ?_⟩
  · have ha := Complex.abs_re_le_norm (special (family x))
    rw [abs_of_neg h₀] at ha
    linarith only [ha,he]
  obtain ⟨P,hw,_⟩ := Critical.maximizers h D
  exact ⟨P,hw,missing h hn hf hw⟩

end
end Tidal.Tangent
