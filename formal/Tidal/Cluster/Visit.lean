import Tidal.Cluster.Return
import Tidal.Cluster.Far

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {u : ℕ → Bool} {k : ℕ} {x T : ℝ} {R s H n p a : ℕ}

theorem decay (T : ℝ) (x : ℝ) (ha : a ≤ n) :
    64*radius x n T*Q x a^2 ≤ 128*(1/2:ℝ)^(n-a)/T^2 := by
  unfold radius
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [early x ha]

theorem extend (h : Hit u (grid R s H) (target s H) H n p x)
    (ht : 1 ≤ target s H) (hn : n ≤ endAt s H) (hc : x ∉ danger R s H) :
    Hit u (grid R s H) (target s H) n n p x := by
  refine ⟨h.toBlock,h.nonempty,h.penult,h.speed,?_⟩
  rintro ⟨a,ha,_,j,hj⟩
  rcases le_total (n-a) H with hh|hh
  · exact h.clear ⟨a,ha,hh,j,hj⟩
  apply hc
  refine mem_iUnion₂.mpr ⟨a,Finset.mem_range.mpr (Nat.lt_succ_of_le (ha.trans hn)),j,
    hj.trans ((decay _ x ha).trans ?_)⟩
  refine (div_le_self (by positivity) (one_le_pow₀ ht)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh)
    (by norm_num)

/-- Repeated rapid growth with simultaneous protection of all readings
back to the initial one, on a lattice just below the growth scale. -/
theorem marked_visits {M : ℕ} (hM : 400000000 ≤ M) (hR : 1 < R) (s : ℕ) {σ : ℝ} (hs : Streak.Sign σ)
    (hty : Spelling.tally u k = s) (hf : u k = true) :
    ∀ᵐ x ∂phase, ∃ᶠ H in atTop, ∃ n ∈ Icc (batch s H) (endAt s H),
      Streak.side σ n = 1 ∧ M ≤ digit x (n-1) ∧ largeAt u M n (n+k) x ∧
      Hit u (grid R s H) (target s H) n n (n+(k+1)) x := by
  filter_upwards [recurring hM hR s hs hty hf,far hR s] with x hx h
  refine (hx.and_eventually (h.and ((eventually_ge_atTop 1).and
    (iter_top.eventually (eventually_ge_atTop 1))))).mono ?_
  rintro H ⟨⟨n,hn,hσ,hd,hh,he⟩,hc,hH,hl⟩
  have ht : 1 ≤ (batch s H : ℝ) := by exact_mod_cast hH.trans (batch_ge s H)
  exact ⟨n,hn,hσ,hd,hh,extend he (ht.trans (target_bounds s hH hl).1) hn.2 hc⟩

theorem visits (hR : 1 < R) (s : ℕ) {σ : ℝ} (hs : Streak.Sign σ)
    (hty : Spelling.tally u k = s) (hf : u k = true) :
    ∀ᵐ x ∂phase, ∃ᶠ H in atTop, ∃ n ∈ Icc (batch s H) (endAt s H),
      Streak.side σ n = 1 ∧ Hit u (grid R s H) (target s H) n n (n+(k+1)) x := by
  filter_upwards [marked_visits le_rfl hR s hs hty hf] with x hx
  exact hx.mono fun _ ⟨n,hn,hσ,_,_,h⟩ => ⟨n,hn,hσ,h⟩

end
end Tidal.Cluster
