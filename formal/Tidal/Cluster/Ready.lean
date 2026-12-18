import Tidal.Cluster.Size

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

structure Ready (d x A T : ℝ) (n : ℕ) : Prop where
  small : d ≤ 1/200000
  count : (n+1:ℝ) ≤ d*T
  lattice : 1 ≤ A
  fine : A ≤ d*T^2
  growth : 1 ≤ T
  tiny : Cluster.mesh x n ≤ 1/T^2

variable {d x A T : ℝ} {R n : ℕ}

theorem Ready.pos (h : Ready d x A T n) : 0 < T := zero_lt_one.trans_le h.growth

theorem Ready.width (h : Ready d x A T n) {k : ℕ} (hk : mesh x n ≤ T*mesh x k) :
    radius x n T ≤ d*mesh x k := by
  have hl : 1 ≤ d*T := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h.count
  rw [radius,div_le_iff₀ (sq_pos_of_pos h.pos)]
  linarith only [hk,le_mul_of_one_le_left (mul_nonneg h.pos.le (positive x k).le) hl]

theorem ready (hR : 1 < R) (hd : 0 < d) (hd' : d ≤ 1/200000) (s : ℕ) :
    ∀ᶠ H in atTop, ∀ x n, n ∈ Icc (batch s H) (endAt s H) →
      Ready d x (grid R s H) (target s H) n := by
  have hz := (summable_pow_mul_geometric_of_norm_lt_one 4
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)).tendsto_atTop_zero.comp (batch_top s)
  filter_upwards [eventually_ge_atTop 1,iter_top.eventually (eventually_ge_atTop 1),
    (iter_top.const_mul_atTop hd).eventually (eventually_ge_atTop (2*R:ℝ)),
    (iter_top.const_mul_atTop hd).eventually (eventually_ge_atTop (4*s+7:ℝ)),
    hz.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with H hH hl h₁ h₂ h₃ x n hn
  have hb : 1 ≤ (batch s H:ℝ) := by exact_mod_cast hH.trans (batch_ge s H)
  obtain ⟨ht,hu⟩ := target_bounds s hH hl
  have hp := zero_lt_one.trans_le (hb.trans ht)
  refine ⟨hd',?_,lower hR s H,fine hR s hH hl h₁,hb.trans ht,?_⟩
  · have hg : (n:ℝ) ≤ (4*s+6:ℝ)*batch s H := by
      exact_mod_cast (show n ≤ (4*s+6)*batch s H from hn.2)
    change 4*s+7 ≤ d*log (log H) at h₂
    have hh := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (batch s H))
      (one_le_pow₀ (n := s+1) (logs hl hH))
    unfold Cluster.target
    linarith only [hg,hb,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (batch s H)),
      mul_le_mul_of_nonneg_right hh (mul_nonneg hd.le (zero_le_one.trans hl))]
  rw [le_div_iff₀ (sq_pos_of_pos hp)]
  refine (mul_le_mul ((mesh_bound x n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.1) two_pos.le))
    (pow_le_pow_left₀ hp.le hu _) (sq_nonneg _) (by positivity)).trans ?_
  change (batch s H:ℝ)^4*(1/2:ℝ)^batch s H ≤ 1/2 at h₃
  linarith only [h₃]

end
end Tidal.Cluster
