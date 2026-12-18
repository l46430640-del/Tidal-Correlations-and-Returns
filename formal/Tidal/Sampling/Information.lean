import Tidal.Sampling.Mixture
import Tidal.Crossover.Weight

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory
open scoped Classical ENNReal

open Crossover

variable {N k d : ℕ} {x y z δ : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}

def contrast (N k : ℕ) := min 1 (max (log N/(k*h)-1) 0)

theorem contrast_mem (N k : ℕ) : contrast N k ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_right ..),min_le_left ..⟩

theorem full_contrast (hk : 0 < k) (hs : 2*(k:ℝ)*h ≤ log N) : contrast N k = 1 := by
  have hh := hpos
  exact min_eq_left ((le_sub_iff_add_le.mpr ((le_div_iff₀ (by positivity)).mpr
    (by linarith))).trans (le_max_left ..))

theorem no_contrast (hk : 0 < k) (hs : log N ≤ k*h) : contrast N k = 0 := by
  have hh := hpos
  rw [contrast,max_eq_right (sub_nonpos.mpr ((div_le_one (by positivity)).mpr hs)),
    min_eq_right zero_le_one]

theorem contrast_eq (N : ℕ) (hk : 0 < k) :
    reach N (2*k)-reach N k = reach N k * contrast N k := by
  have hh := hpos
  rcases le_total (log N) (k*h) with hs|hs
  · rw [no_contrast hk hs,reach_full hs le_rfl,
      reach_full hs (show k ≤ 2*k by omega),mul_zero,sub_self]
  unfold reach
  rw [Nat.cast_mul,Nat.cast_ofNat,min_eq_left hs]
  rcases le_total (2*(k:ℝ)*h) (log N) with ht|ht
  · rw [full_contrast hk ht,min_eq_left ht]
    ring
  rw [min_eq_right ht,contrast,max_eq_left (sub_nonneg.mpr ((one_le_div (by positivity)).mpr hs)),
    min_eq_right (sub_le_iff_le_add.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith)))]
  field_simp

def read (x y : ℝ) (N k : ℕ) :=
  information N (column x k) (column y k) / reach N k

theorem normalize {t : ℝ} (hn : 0 < N) (hk : 0 < k) (hr : 0 < reach N k)
    (he : |joint (x,y) N k-(N*reach N k-t*(reach N (2*k)-reach N k))| ≤
      19*N+3*(δ*N*reach N k)) :
    |read x y N k - (1-t/N*contrast N k)| ≤ 19/reach N k+3*δ := by
  rw [contrast_eq N hk] at he
  rw [read,joint_eq,div_div,div_sub' (by positivity),abs_div,
    abs_of_pos (by positivity : 0 < N*reach N k)]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [show (N:ℝ)*reach N k*(1-t/N*contrast N k) = N*reach N k-t*(reach N k*contrast N k) by
    field_simp]
  exact he.trans_eq (by field_simp)

theorem enough (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ N ≥ K, ∀ k ≥ K,
      0 < reach N k ∧ 19/reach N k ≤ δ := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((log_large.eventually
    (eventually_ge_atTop (19/δ))).and ((tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (19/δ))).and (eventually_gt_atTop (0:ℕ))))
  refine ⟨K,(hK _ le_rfl).2.2,fun N hN k hk => ?_⟩
  have ht : 19/δ ≤ reach N k :=
    le_min ((hK k hk).2.1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) speed))
      (hK N hN).1
  have hp := lt_of_lt_of_le (by positivity : 0 < 19/δ) ht
  exact ⟨hp,(div_le_iff₀ hp).mpr (by linarith only [(div_le_iff₀ hd).mp ht])⟩

def curve (N k : ℕ) (w : ℝ) := 1-w*contrast N k

theorem curve_lip (N k : ℕ) (a b : ℝ) :
    |curve N k a-curve N k b| ≤ |a-b| := by
  rw [curve,curve,sub_sub_sub_cancel_left,← sub_mul,abs_mul,abs_sub_comm b a,
    abs_of_nonneg (contrast_mem ..).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (contrast_mem ..).2

theorem separated (he : Ordinary (x,y)) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K,
      |read x x N k - 1| < δ ∧ |read x y N k - curve N k 1| < δ := by
  let e := δ/5
  have hh : 0 < e := by unfold e; positivity
  obtain ⟨K,hK,h⟩ := both_checked hh
  obtain ⟨J,hJ,hj⟩ := enough hh
  obtain ⟨B,hb⟩ := eventually_atTop.mp he.enough
  refine ⟨max B (max J K), fun N hn k hk => ?_⟩
  obtain ⟨hr,ha⟩ := hj N (by omega) k (by omega)
  obtain ⟨h₁,h₂⟩ := h N (by omega) k (by omega) _ (hb N (by omega))
  have ht {z t : ℝ} (hu :
      |joint (x,z) N k - (N*reach N k-t*(reach N (2*k)-reach N k))| ≤
      19*N+3*(e*N*reach N k)) :
      |read x z N k - curve N k (t/N)| < δ := by
    refine (normalize (by omega) (by omega) hr hu).trans_lt ?_
    unfold e at *
    linarith only [ha,hd]
  have h₃ := h₂ x (fun _ _ => rfl)
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · simpa only [curve,zero_div,zero_mul,sub_zero] using ht (z := x) (t := 0)
      (by
        rw [zero_mul,sub_zero]
        exact h₃.trans (by linarith))
  simpa only [div_self hn'.ne'] using ht (z := y) (t := N)
    (by rw [show N*reach N k-N*(reach N (2*k)-reach N k) =
      N*(2*reach N k-reach N (2*k)) by ring]; exact h₁.trans (le_add_of_nonneg_left (by positivity)))

theorem transition (h : Track x Y D) (hx : Ordinary (x,z)) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ ε in 𝓝[D] 0, ∀ N ≥ K, ∀ k ≥ K,
      |read x (Y ε) N k - curve N k (2*ramp (horizon ε) N)| < δ := by
  let e := δ/6
  have hh : 0 < e := by unfold e; positivity
  obtain ⟨K,hK⟩ := changing h hx hh
  obtain ⟨J,hJ,hj⟩ := enough hh
  have hl := nhdsWithin_mono 0 h.positive
  refine ⟨max J K,?_⟩
  filter_upwards [hK,(Metric.tendsto_nhds.mp h.base.ratio _ hh).filter_mono hl,
    ((depth_top x).eventually (eventually_gt_atTop 0)).filter_mono hl,
    (horizon_top.eventually (eventually_ge_atTop 0)).filter_mono hl] with ε he hr hp ht N hn k hk
  obtain ⟨ha,hb⟩ := hj N (by omega) k (by omega)
  have hn' : 0 < N := by omega
  have hc := normalize hn' (by omega) ha (he N (by omega) k (by omega))
  refine (abs_sub_le _ (curve N k (Crossover.weight (depth x ε) N)) _).trans_lt ?_
  apply lt_of_le_of_lt (add_le_add hc (curve_lip ..))
  rw [weight_ramp _ hn',← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.dist_eq] at hr
  unfold e at *
  linarith only [hr,hb,ramp_move hp ht hn',hd]

end
end Tidal.Sampling
