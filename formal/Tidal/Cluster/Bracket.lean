import Tidal.Cluster.Binary

open Set Filter Topology Real MeasureTheory
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {A C d B η σ x y θ r ε : ℝ} {n k i : ℕ}

/-- The bit date is fixed. The length date can be one earlier,
or more than k later. -/
def Across (k : ℕ) (j : Fin 2) (i g n : ℕ) :=
  g = i+1 ∧ (if j = 0 then i+1+k < n else n = i)

private theorem lag (t : Rival.Trial A C d B η σ ε x y) (hp : 0 < ε)
    (hc : ε < exp (-(Streak.rate*k+log (80*6)+2*log 2))*mesh x i)
    (hg : gap x y = i) (hn : i < Echo.splitAt x y) : i+k < Echo.splitAt x y := by
  have he : Streak.Near 6 x y ε :=
    ⟨by norm_num,t.left.typical.1,t.right.typical.1,hp,by linarith only [t.lower,hp],t.upper⟩
  have hb : Letter.bits x i ≠ Letter.bits y i := hg ▸ t.bits.1
  have hu := (abs_le.mp (he.band t.left t.right hn.le hb).2).2
  rw [mesh_eq,← exp_add,← log_lt_iff_lt_exp hp] at hc
  unfold m at hu
  by_contra! hh
  have ht : (Echo.splitAt x y : ℝ) ≤ (i:ℝ)+k := by exact_mod_cast hh
  linarith only [hc,hu,mul_le_mul_of_nonneg_left ht Streak.rate_pos.le]

private theorem edge (t : Rival.Trial A C d B η σ ε x y) (hs : Streak.Sign σ)
    (hr : r ∈ Ioo (0:ℝ) (1/4096)) (ht : θ ∈ Ioc (0:ℝ) 1)
    (hj : 16 ≤ Rival.jump x i) (he : ε ∈ Ioo (θ*(r*mesh x (i+1))) (r*mesh x (i+1)))
    (hu : Rival.Edge σ (θ*r) i (gaussMap^[i+1] x)) :
    Rival.History x y i ∧ Echo.splitAt x y = i ∧ gap x y = i+1 := by
  let ρ := ε / Rival.width x i
  have hw := Rival.width_pos x i
  have hv : ρ ∈ Ioo (θ*r) r := by
    rw [mem_Ioo,lt_div_iff₀ hw,div_lt_iff₀ hw,mul_assoc]
    exact he
  have hρ : ρ ∈ Ioo (0:ℝ) (1/4096) := ⟨(mul_pos ht.1 hr.1).trans hv.1,hv.2.trans hr.2⟩
  have hz : Rival.Edge σ ρ i (gaussMap^[i+1] x) := by
    rcases hu with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact .inl ⟨h₁,by linarith only [h₂,hv.1]⟩
    exact .inr ⟨h₁,by linarith only [h₂,hv.1]⟩
  have he' : ρ*Rival.width x i = ε := div_mul_cancel₀ _ hw.ne'
  apply Rival.early t.left t.right hj hρ hs t.direction hz
  · rw [mul_assoc,he']
    linarith only [t.lower,abs_nonneg (x-y)]
  rw [mul_assoc,he']
  exact t.upper

/-- The late trial crosses the median in a long run of twos.
The early one crosses an endpoint of the preceding digit. -/
theorem brackets (hs : Streak.Sign σ) (k : ℕ) :
    ∃ r ∈ Ioc (0:ℝ) (1/4096), Choices σ r (Across k) := by
  obtain ⟨r,hr,hv⟩ := exists_between (show (0:ℝ) <
    min (1/4096) (exp (-(Streak.rate*k+log (80*6)+2*log 2))) by positivity)
  obtain ⟨hu,hr'⟩ := lt_min_iff.mp hv
  refine ⟨r,⟨hr,hu.le⟩,?_⟩
  intro θ ht E z f ha
  have hp := mul_pos ht.1 hr
  have hl := (mul_le_of_le_one_left hr.le ht.2).trans hu.le
  have hb : θ*r*4096 ∈ Ioc (0:ℝ) 1 := ⟨by positivity,by linarith only [hl]⟩
  suffices ∀ᶠ i in atTop, ∀ j : Fin 2, ∃ l ∈ E, Agree (i+1) z (f l) ∧
      (if j = 0 then Pivot σ (θ*r*4096) j (i+1) (f l) else
        Rival.Edge σ (θ*r) i (gaussMap^[i+1] (f l))) by
    filter_upwards [this] with i hi
    choose l hh ha' hp' using hi
    refine ⟨l,fun j => ⟨hh j,ha' j,?_⟩⟩
    rintro _ rfl n ht' hn hj ε he A C d B η y t
    have hh' := hp' j
    unfold Across
    split at hh'
    next hj' =>
      have hi : ε ∈ Ioo (θ*r*4096*(mesh (f (l j)) (i+1)/4096)) (mesh (f (l j)) (i+1)/4096) := by
        have := mul_le_mul_of_nonneg_right hu.le (positive (f (l j)) (i+1)).le
        constructor <;> linarith only [he.1,he.2,this]
      obtain ⟨hy,ho⟩ := hh'.order hs hb.2 hi t ht' (Nat.lt_succ_of_le hn)
      rw [Order,if_pos hj'] at ho
      rw [if_pos hj']
      exact ⟨Rival.origin t.left t.right hy hj,ho.1,lag t
        ((mul_pos ht.1 (mul_pos hr (positive ..))).trans he.1)
        (he.2.trans_le (mul_le_mul_of_nonneg_right hr'.le (positive ..).le)) ho.1 ho.2⟩
    next hj' =>
      rw [if_neg hj']
      obtain ⟨h₁,h₂,h₃⟩ := edge t hs ⟨hr,hu⟩ ht hj he hh'
      exact ⟨h₁,h₃,h₂⟩
  filter_upwards [pivots ha hs hb,ha 0 (θ*r/16) le_rfl (by linarith only [hl])
    (by positivity),ha (1-θ*r/16) 1 (by linarith only [hl]) le_rfl (by linarith only [hp])]
    with i h₀ h₁ h₂ j
  by_cases hj : j = 0
  · simp only [if_pos hj]
    obtain ⟨l,h⟩ := h₀
    exact ⟨l j,h j⟩
  simp only [if_neg hj]
  rcases hs.side i with h|h
  · obtain ⟨_,⟨l,he,rfl⟩,hz,hy⟩ := h₁
    exact ⟨l,he,hz,.inl ⟨h,hy.2⟩⟩
  obtain ⟨_,⟨l,he,rfl⟩,hz,hy⟩ := h₂
  exact ⟨l,he,hz,.inr ⟨h,hy.1⟩⟩

end
end Tidal.Cluster
