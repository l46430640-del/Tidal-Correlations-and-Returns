import Tidal.Ribbon.Box

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ribbon
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave
open scoped ENNReal
variable {C L a b d δ t s u T r A p : ℝ} {x y z : State} {U : Set State}
  {v w : Screen} {D : Datum} {K : Set Datum} {m : ℕ}
variable {o : Orbit}

theorem launched (h : Bounds a b C) (hf : Fits a C D) (T : ℝ) :
    ∃ o : Orbit, o.a = 0 ∧ State.chart o 0 = launch T D := by
  have hp := (mul_pos two_pos h.speed).trans_le hf.1
  exact exists_orbit (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _))

theorem Bounds.rate (h : Bounds a b C) :
    0 < driftRate b C ∧ driftRate b C ≤ 1 := by
  have hc := one_pos.trans_le h.heat
  have hb := h.mass
  unfold driftRate
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem entrance (h : Bounds a b C) :
    ∀ᶠ T in atTop, ∀ {D}, Fits a C D → Balanced (driftRate b C) (launch T D) →
      ∀ {o : Orbit}, o.a = 0 → State.chart o 0 = launch T D → Entry o a b C := by
  have hc := one_pos.trans_le h.heat
  have hb := h.mass
  have he := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).div_const (2*C)
  simp only [zero_div] at he
  filter_upwards [eventually_ge_atTop 0,he.eventually (ge_mem_nhds h.speed)]
    with T ht ha D hf hd o h₀ hy
  have hr : o.T 0 = T := congrFun hy 0
  refine ⟨h₀,by rw [h₀]; exact congrFun hy 1,?_,?_,h.speed,h.mass,h.unit,?_,
    by rwa [h₀,hr],?_,by rwa [hy]⟩
  · rw [h₀,← chart_h h₀.le,hy]
    exact (volume_start hf T).1
  · rw [h₀,show o.p 0 = D 0 from congrFun hy 2]
    exact hf.1
  · nlinarith [h.lower]
  unfold delay
  rw [h₀,hr,← mul_div_assoc,mul_comm]
  simpa only [pow_one] using ha

theorem exceptional (h : Bounds a b C) (hK : MeasurableSet K)
    (hk : ∀ D ∈ K, Fits a C D) :
    ∃ η > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ T in atTop,
      volume (misses K (driftRate b C) T) ≤ ENNReal.ofReal (B*exp (-η*T)) := by
  obtain ⟨r,w⟩ := Width.exists h
  let L := max 1 (16/driftRate b C)
  have hl : 1 ≤ L := le_max_left ..
  have hl' := one_pos.trans_le hl
  have hc := one_pos.trans_le h.heat
  have hw := h.weight_pos w
  have hd : 16 ≤ driftRate b C*L := (div_le_iff₀' h.rate.1).mp (le_max_right ..)
  refine ⟨rate L,div_pos (log_pos (by norm_num)) (by positivity),price a r C L,
    by unfold price cost; positivity,?_⟩
  filter_upwards [power h w hl hd h.rate.2] with T ht
  exact ht _ (misses_measurable hK _ T) fun _ hz => ⟨hk _ hz.1,hz.2⟩

end
end Tidal.Ribbon
