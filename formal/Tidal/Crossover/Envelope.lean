import Tidal.Crossover.Profile

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

variable {δ η x : ℝ} {Y : ℝ → ℝ} {D : Set ℝ} {r : ℕ} {F : Word r → ℝ}

def discord (w : Word 1) : ℝ := if (w 0).1.2 ≠ (w 0).2.2 then 1 else 0

theorem discord_range (w : Word 1) : discord w ∈ Icc (0:ℝ) 1 := by
  unfold discord
  split <;> simp

theorem discord_product : product discord = 1/2 := by
  have he := integral_add error_test.int (integrable_const (1/2 : ℝ))
  rw [error_test.centered,zero_add] at he
  change (∫ p, mismatch p ∂invariant) = 1/2
  simpa only [error,sub_add_cancel,integral_const,probReal_univ,one_smul] using he

theorem discord_payoff (u : Trial) :
    payoff u discord = matched mismatch u.p u.N u.s u.t/u.s.card := by
  simp only [payoff,meanOn,Trial.starts,Nat.sub_self,Nat.sub_zero,matched,Deviation.total,
    sample,discord,labels,listed,record,token,Fin.val_zero,add_zero,mismatch]

theorem pay_all (x y : ℝ) (N : ℕ) : payoff (entire (x,y) N) discord = fraction x y N := by
  rw [discord_payoff]
  simp only [entire,matched,Deviation.total,sample,range_index,Finset.card_range,fraction,
    count,diagSum]

theorem prior_pos (u : Trial) (k : ℕ) (hf : ∀ w, 0 ≤ F w) : 0 ≤ prior u k F :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => hf _)) (Nat.cast_nonneg _)

theorem payoff_pos (u : Trial) (hf : ∀ w, 0 ≤ F w) : 0 ≤ payoff u F :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => hf _)) (Nat.cast_nonneg _)

theorem Track.floor (h : Track x Y D) (r : ℕ) (hd : 0 < δ) :
    ∃ η > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ u : Trial, u.p = (x,Y ε) → 0 < u.N →
      (u.holes ≤ η*u.N ∨ (u.N:ℝ) ≤ horizon ε) →
      ∀ F : Word r → ℝ, (∀ w, F w ∈ Icc 0 1) →
        2*ramp (horizon ε) u.N*product F ≤ payoff u F+δ := by
  obtain ⟨η,hη,hs⟩ := h.profile r hd
  refine ⟨η,hη,?_⟩
  filter_upwards [hs] with ε he u hu hn hb F hf
  have hl := fun w => (hf w).1
  rcases hb with hb|hb
  · have ht := (abs_le.mp (he u hu hn hb F
      (fun w => by rw [abs_of_nonneg (hl w)]; exact (hf w).2))).1
    linarith only [ht,prior_pos u (depth x ε) hl]
  rw [ramp,max_eq_right (sub_nonpos.mpr ((one_le_div (by positivity)).mpr hb))]
  simpa using add_nonneg (payoff_pos u hl) hd.le

def attainable (x y : ℝ) (N : ℕ) (b : ℝ) :=
  {z | ∃ u : Trial, u.p = (x,y) ∧ u.N = N ∧ u.holes ≤ b ∧ z = payoff u discord}

def optimum (x y : ℝ) (N : ℕ) (b : ℝ) := sInf (attainable x y N b)

theorem attainable_uncut (x y : ℝ) (N : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    fraction x y N ∈ attainable x y N b :=
  ⟨entire (x,y) N,rfl,rfl,by rwa [entire_holes],(pay_all ..).symm⟩

theorem optimum_le (x y : ℝ) (N : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    optimum x y N b ≤ fraction x y N := by
  apply csInf_le _ (attainable_uncut x y N hb)
  refine ⟨0,?_⟩
  rintro z ⟨u,_,_,_,rfl⟩
  exact payoff_pos _ (fun w => (discord_range w).1)

theorem Track.optimal (h : Track x Y D) (hd : 0 < δ) :
    ∃ η > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ N : ℕ, 0 < N → ∀ b : ℝ, 0 ≤ b →
      (b ≤ η*N ∨ (N:ℝ) ≤ horizon ε) →
        |optimum x (Y ε) N b - ramp (horizon ε) N| < δ := by
  obtain ⟨η,hη,hf⟩ := h.floor 1 (half_pos hd)
  refine ⟨η,hη,?_⟩
  filter_upwards [hf,Metric.tendstoUniformlyOn_iff.mp h.uniform _ hd] with ε he hs N hn b hb hg
  have hl : ramp (horizon ε) N-δ/2 ≤ optimum x (Y ε) N b := by
    apply le_csInf ⟨_,attainable_uncut _ _ _ hb⟩
    rintro z ⟨u,hu,rfl,hh,rfl⟩
    have ht := he u hu hn (hg.imp_left hh.trans) discord discord_range
    rw [discord_product] at ht
    linarith only [ht]
  have hr := hs N hn
  rw [Real.dist_eq,zero_sub,abs_neg,abs_lt] at hr
  rw [abs_lt]
  constructor <;> linarith only [hl,hd,hr.2,optimum_le x (Y ε) N hb]

theorem small_budget {b : ℕ → ℕ}
    (hb : Tendsto (fun n => (b n:ℝ)/n) atTop (𝓝 0))
    (hη : 0 < η) (hD : D ⊆ Ioi 0) :
    ∀ᶠ ε in 𝓝[D] 0, ∀ n : ℕ, 0 < n → (b n:ℝ) ≤ η*n ∨ (n:ℝ) ≤ horizon ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.eventually_le_const hη)
  filter_upwards [(horizon_top.mono_left (nhdsWithin_mono _ hD)).eventually
    (eventually_ge_atTop (N:ℝ))] with ε he n hn
  rcases le_total N n with h|h
  · exact .inl ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp (hN n h))
  exact .inr ((Nat.cast_le.mpr h).trans he)

/-- Uniform over all positive lengths: even choosing the best
alignment after examining both records cannot beat the crossover. -/
theorem Track.envelope (h : Track x Y D) {b : ℕ → ℕ}
    (hb : Tendsto (fun n => (b n:ℝ)/n) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun ε N => optimum x (Y ε) N (b N) - ramp (horizon ε) N)
      (fun _ => 0) (𝓝[D] 0) (Ioi 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hd
  obtain ⟨η,hη,hu⟩ := h.optimal hd
  filter_upwards [hu,small_budget hb hη h.positive] with ε he hr n hn
  rw [Real.dist_eq,zero_sub,abs_neg]
  exact he n hn _ (Nat.cast_nonneg _) (hr n hn)

end
end Tidal.Crossover
