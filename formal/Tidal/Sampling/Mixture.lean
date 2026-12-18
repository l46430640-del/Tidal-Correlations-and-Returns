import Tidal.Sampling.Prefix
import Tidal.Crossover.Curve

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory
open scoped Classical ENNReal

variable {A M N k : ℕ} {δ : ℝ} {p : Pair}

theorem log_nat_nonneg (N : ℕ) : 0 ≤ log N := by
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · simp
  exact log_nonneg (by exact_mod_cast hn)

theorem reach_pos (N k : ℕ) : 0 ≤ reach N k :=
  le_min (mul_nonneg (Nat.cast_nonneg _) hpos.le) (log_nat_nonneg N)

theorem reach_le (N k : ℕ) : reach N k ≤ log N := min_le_right ..

theorem reach_mono (hs : M ≤ N) (k : ℕ) : reach M k ≤ reach N k := by
  rcases Nat.eq_zero_or_pos M with rfl|hm
  · simpa [reach,min_eq_right (show 0 ≤ (k:ℝ)*h from mul_nonneg (Nat.cast_nonneg _) hpos.le)]
      using reach_pos N k
  exact min_le_min le_rfl (log_le_log (by positivity) (Nat.cast_le.mpr hs))

theorem reach_double (N k : ℕ) : reach N k ≤ reach N (2*k) ∧ reach N (2*k) ≤ 2*reach N k := by
  refine ⟨min_le_min (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega)) hpos.le) le_rfl,?_⟩
  unfold reach
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact min_le_min le_rfl (by linarith only [log_nat_nonneg N])

theorem resize (hs : M ≤ N) (k : ℕ) :
    |M*reach M k-M*reach N k| ≤ N := by
  rcases Nat.eq_zero_or_pos M with rfl|hm
  · simp
  have hp : (0:ℝ) < M := by positivity
  have hn := hp.trans_le (Nat.cast_le.mpr hs)
  have he := log_increment hp hn (show (N:ℝ) ≤ M + (N:ℝ) by simp)
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left (abs_min_sub_min_le_max ..) hp.le).trans
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),
    abs_of_nonpos (sub_nonpos.mpr (log_le_log hp (Nat.cast_le.mpr hs))),neg_sub]
  exact (le_div_iff₀' hp).mp he

theorem short {p : Pair} (hm : M ≤ N) (hs : M*log N ≤ (N:ℝ)) (k : ℕ) :
    |joint p M k-M*(2*reach N k-reach N (2*k))| ≤ 3*N := by
  have hf : (M:ℝ)*log M ≤ N := by
    rcases Nat.eq_zero_or_pos M with rfl|hp
    · simp
    exact (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (Nat.cast_le.mpr hm))
      (Nat.cast_nonneg M)).trans hs
  have he : M*(2*reach N k-reach N (2*k)) ∈ Icc (0:ℝ) N := by
    have ha := reach_double N k
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha.2),
      (mul_le_mul_of_nonneg_left (by linarith only [ha.1,reach_le N k]) (Nat.cast_nonneg M)).trans hs⟩
  have h₁ := total_mem M (column p.1 k)
  have h₂ := total_mem M (column p.2 k)
  have h₃ := total_mem M (sample k k p)
  rw [joint,abs_le]
  constructor <;> linarith only [he.1,he.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hf]

theorem merge (hd : 0 ≤ δ) (he : A+M=N)
    (ha : |joint p A k-A*reach A k| ≤ 3*(4*A+δ*A*reach A k))
    (hm : M*log N ≤ (N:ℝ) ∨
      |joint (moves A A p) M k-M*(2*reach M k-reach M (2*k))| ≤ 3*(δ*M*reach M k)) :
    |joint p N k - (N*reach N k-M*(reach N (2*k)-reach N k))| ≤
      19*N + 3*(δ*N*reach N k) := by
  have ha₁ : A ≤ N := by omega
  have hm₁ : M ≤ N := by omega
  have ha₂ := abs_le.mp (resize ha₁ k)
  have hm₂ := abs_le.mp (resize hm₁ k)
  have hm₃ := abs_le.mp (resize hm₁ (2*k))
  have bound : |joint (moves A A p) M k-M*(2*reach N k-reach N (2*k))| ≤
      3*N+3*(δ*M*reach N k) := by
    rcases hm with hh|hh
    · exact (short hm₁ hh k).trans (le_add_of_nonneg_right (by
        have := reach_pos N k; positivity))
    have ht := mul_le_mul_of_nonneg_left (reach_mono hm₁ k) (show 0 ≤ δ*M by positivity)
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,ht,
      hm₂.1,hm₂.2,hm₃.1,hm₃.2]
  have ht := mul_le_mul_of_nonneg_left (reach_mono ha₁ k) (show 0 ≤ δ*A by positivity)
  have hs := joint_split p A M k
  rw [he] at hs
  have hN : (A:ℝ)+M=N := by exact_mod_cast he
  rw [abs_le]
  constructor <;> linarith only [congrArg (fun z => z*reach N k) hN,
    congrArg (fun x => δ*x*reach N k) hN,
    (abs_le.mp ha).1,(abs_le.mp ha).2,ha₂.1,ha₂.2,ht,(abs_le.mp hs).1,(abs_le.mp hs).2,
    (abs_le.mp bound).1,(abs_le.mp bound).2,hN,show (A:ℝ) ≤ N by exact_mod_cast ha₁]

open Crossover
variable {B x z : ℝ} {Y : ℝ → ℝ} {D : Set ℝ} {d : ℕ}

/-- On the square-root grid the uncontrolled samples have at
most order log squared many starts. -/
theorem small_tail (hB : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ d, (N-d).sqrt < span B d →
      ((N-d:ℕ):ℝ)*log N ≤ N := by
  have ht := (tendsto_pow_log_div_mul_add_atTop 1 (-2) 3 one_ne_zero).comp size_top
  have hp : (0:ℝ) < 1/(B+1)^2 := by positivity
  filter_upwards [ht.eventually_le_const hp,log_large.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N hn hl hN d hd
  rcases le_total N d with hh|hh
  · simp [Nat.sub_eq_zero_of_le hh]
  have ha : log N ≤ log (size N) :=
    log_le_log (by positivity) (by unfold size; linarith)
  have hb : (span B d:ℝ) ≤ (B+1)*log (size N) := by
    have h₁ := (span_bounds hB d).2
    have h₂ := log_le_log (size_pos d) (show size d ≤ size N by
      unfold size; exact add_le_add (Nat.cast_le.mpr hh) le_rfl)
    linarith only [ha,hl,h₁,mul_le_mul_of_nonneg_left h₂ hB]
  have hc : ((N-d:ℕ):ℝ) ≤ (span B d:ℝ)^2 := by
    exact_mod_cast (show N-d ≤ (span B d)^2 by rw [sq]; exact (Nat.sqrt_lt.mp hd).le)
  refine (mul_le_mul (hc.trans (pow_le_pow_left₀ (by positivity) hb 2))
    ha (log_nat_nonneg N) (sq_nonneg _)).trans ?_
  change log (size N)^3 / (1*size N + -2) ≤ _ at hn
  rw [show 1*size N + -2 = N by unfold size; ring,
    div_le_div_iff₀ (by positivity) (by positivity)] at hn
  linarith only [hn]

def Ordinary (p : Pair) := ∀ᶠ n in atTop, Checked n p

theorem Ordinary.enough (he : Ordinary p) :
    ∀ᶠ N : ℕ in atTop, Checked N.sqrt p := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  exact (eventually_ge_atTop (m*m)).mono (fun _ h => hm _ (Nat.le_sqrt.mpr h))

theorem track_tests (h : Track x Y D) :
    ∃ B > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ M : ℕ, span B (depth x ε) ≤ M.sqrt →
      Checked M.sqrt (shifted x (Y ε) (depth x ε)) := by
  obtain ⟨η,hη,B,hB,hb⟩ := h.blocks 0
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with ε he M hm
  exact (he (entire _ M.sqrt) hm rfl (by
    rw [entire_holes]; exact mul_nonneg hη.le (Nat.cast_nonneg _))).sampling

theorem changing (h : Track x Y D) (hx : Ordinary (x,z)) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ ε in 𝓝[D] 0, ∀ N ≥ K, ∀ k ≥ K,
      |joint (x,Y ε) N k - (N*reach N k-((N-depth x ε:ℕ):ℝ)*
        (reach N (2*k)-reach N k))| ≤ 19*N + 3*(δ*N*reach N k) := by
  obtain ⟨B,hB,hb⟩ := track_tests h
  obtain ⟨I,hI,hi⟩ := both_checked hd
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hx.enough
  obtain ⟨H,hH⟩ := eventually_atTop.mp (small_tail hB.le)
  let K := max (max I J) H
  have ht := (depth_top x).mono_left (nhdsWithin_mono 0 h.positive)
  refine ⟨K,?_⟩
  filter_upwards [h.common,hb,ht.eventually (eventually_ge_atTop K),
    (span_top hB |>.comp ht).eventually (eventually_ge_atTop I)] with ε he hu hε hv
  intro N hN k hk
  let a := depth x ε
  have h₁ : I ≤ min N a := by unfold a; unfold K at *; omega
  have h₂ : J ≤ min N a := by unfold a; unfold K at *; omega
  have h₃ : I ≤ k := by unfold K at *; omega
  refine merge hd.le (show min N a + (N-a) = N by omega)
    ((hi _ h₁ k h₃ (x,z) (hJ _ h₂)).2 (Y ε) (he.1.mono (min_le_right ..))) ?_
  rcases lt_or_ge (N-a).sqrt (span B a) with hlt|hge
  · exact .inl (hH N (by unfold K at *; omega) a hlt)
  have hm : I ≤ N-a := le_trans hv (hge.trans (Nat.sqrt_le_self _))
  have ha : a ≤ N := by omega
  right
  rw [min_eq_right ha]
  exact (hi _ hm k h₃ _ (hu _ hge)).1

end
end Tidal.Sampling
