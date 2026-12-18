import Tidal.Alert.Sample

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)
open Watch (time)
open Crossover (size size_pos size_le log_size_pos same_Q)
open Letter Letter.Sensor

variable {α : Type} {f : Bool × ℕ → α}
    {x y m K b M p q d A C B η : ℝ} {a n : ℕ}

/-- The point estimate q-1 from one admissible matrix. -/
def Value (A C d B η x : ℝ) (a : ℕ) (p : ℝ) :=
  ∃ (g : Weaver.Metric) (e : Logbook A C x) (N : Tides.Mat),
    Site d g e ∧ Weighted η B e g a N ∧ p = Dial.q N-1

def Exact (f : Bool × ℕ → α) (A C d B η x y m M : ℝ) (n a : ℕ) :=
  ∀ p q, Value A C d B η x a p → Value A C d B η y a q →
    ∀ r s, |r-p| ≤ exp (-M) → |s-q| ≤ exp (-M) →
      Found f r s (4*exp (-min M (2*m))) (n-a)

def Common (A C d B η x y M : ℝ) (a : ℕ) :=
  ∃ w, ∀ z ∈ ({x,y} : Set ℝ), ∀ r, Value A C d B η z a r → |w-r| ≤ exp (-M)

structure Bounds (f : Bool × ℕ → α) (A C d B η x y m K : ℝ) (n a : ℕ) : Prop where
  different : split f x y n
  before : a < n
  high : ∀ M, m+K*log m ≤ time x a+M → Exact f A C d B η x y m M n a
  low : ∀ M, time x a+M ≤ m-K → Common A C d B η x y M a

theorem fixed (hp : Price f x y m K n a) (hk : 0 < K) (hm : 1 ≤ log m)
    (hl : (K+4)*log m ≤ m)
    (he : ∀ z ∈ ({x,y} : Set ℝ), ∀ r, Value A C d B η z a r →
      |r-gaussMap^[a] z| ≤ exp (-(2*m))) :
    Bounds f A C d B η x y m (K+4) n a := by
  have ht := Watch.time_nonneg x a
  refine ⟨hp.different,hp.before,fun M hM p q h₁ h₂ r s hr hs => ?_,fun M hM => ?_⟩
  · let W := min M (2*m)-log 4
    have hw : exp (-W) = 4*exp (-min M (2*m)) := by
      unfold W
      rw [neg_sub,sub_eq_add_neg,exp_add,exp_log (by norm_num : (0:ℝ)<4)]
    have hh : m+K*log m ≤ time x a+W := by
      have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
      unfold W
      rcases le_total M (2*m) with h|h
      · rw [min_eq_left h]; linarith only [hM,hm,h₄]
      rw [min_eq_right h]; linarith only [ht,hl,hm,h₄]
    have h₃ : exp (-M) ≤ exp (-min M (2*m)) := exp_le_exp.mpr (neg_le_neg (min_le_left ..))
    have h₄ : exp (-(2*m)) ≤ exp (-min M (2*m)) := exp_le_exp.mpr (neg_le_neg (min_le_right ..))
    have hi : Input x y a r s W := by
      rw [Input,hw]
      exact ⟨by linarith only [h₃,h₄,hr,he _ (by simp : x ∈ ({x,y} : Set ℝ)) p h₁,
          abs_sub_le r p (gaussMap^[a] x)],
        by linarith only [h₃,h₄,hs,he _ (by simp : y ∈ ({x,y} : Set ℝ)) q h₂,
          abs_sub_le s q (gaussMap^[a] y)]⟩
    have hv := hp.compare _ _ _ hi
    obtain ⟨j,hj⟩ := hv.sufficient hh
    rw [← hw,← hv.correct _ hj,Nat.add_sub_cancel_left]
    exact hj
  have hu : exp (-(2*m)) ≤ exp (-M)/2 := by
    rw [le_div_iff₀ two_pos,show (2:ℝ) = exp (log 2) from (exp_log two_pos).symm,
      ← exp_add,exp_log two_pos,exp_le_exp]
    linarith only [log_two_lt_d9,hM,hk,ht,mul_pos (show 0 < K+4 by positivity)
      (zero_lt_one.trans_le hm),hl]
  have h₁ := hp.blind M (by linarith only [hM])
  refine ⟨gaussMap^[a] x,fun z hz r hr => ?_⟩
  have h₂ := (he _ hz r hr).trans hu
  rw [abs_sub_comm] at h₂
  simp only [mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact h₂.trans (half_le_self (exp_pos _).le)
  linarith only [abs_sub_le (gaussMap^[a] x) (gaussMap^[a] z) r,h₁,h₂]

variable {ι : Type} {l : Filter ι} {X Y u : ι → ℝ} {t k : ι → ℕ} {S : Set ℝ}

theorem Comparison.fixed (c : Comparison l S f X Y u t k) (A C B : ℝ)
    (hd : 0 < d) (hη : 0 < η) :
    ∃ K > 0, ∀ᶠ i in l, ∀ a < k i, 2*log (u i) ≤ a →
      Bounds f A C d B η (X i) (Y i) (u i) K (t i) a := by
  obtain ⟨K,hK,hp⟩ := c.rate
  have hh : 1 < h := by linarith only [Watch.Horizon.speed,log_three_gt_d9]
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (calibration A C B hd hη zero_lt_one hh c.regular)
  refine ⟨K+4,by positivity,?_⟩
  filter_upwards [c.sites,hp,c.late.eventually (eventually_ge_atTop 2),
    c.late.eventually (Selection.log_dominated 1 (K+4)),
    (tendsto_log_atTop.comp c.late).eventually (eventually_ge_atTop (max (J:ℝ) 1))]
    with i hs hp h₂ h₃ h₄ a ha he
  rw [pow_one] at h₃
  obtain ⟨hj,hl⟩ := max_le_iff.mp h₄
  simp only [Function.comp_apply] at hj hl
  refine Alert.fixed (hp _ ha) hK hl h₃ ?_
  rintro z hz r ⟨g,e,N,hg,hf,rfl⟩
  have hz' : z ∈ S := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact hs.1
    exact hs.2
  have hu : 2*u i ≤ power 1 a := by
    have hw := exp_le_exp.mpr he
    rw [two_mul,exp_add,exp_log (show 0 < u i by linarith)] at hw
    rw [power,one_mul]
    exact (mul_le_mul_of_nonneg_right h₂ (by linarith)).trans hw
  exact (hJ a (Nat.cast_le.mp (by linarith only [hj,hl,he] : (J:ℝ) ≤ a)) hz' hg _ hu _
    ⟨N,hf,by simp; positivity⟩).trans (half_le_self (exp_pos _).le)

end
end Tidal.Alert
