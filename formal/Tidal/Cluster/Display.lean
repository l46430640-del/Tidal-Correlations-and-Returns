import Tidal.Cluster.Ready
import Tidal.Cluster.Visit
import Tidal.Grid.History

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {d x y ε Z T P : ℝ} {R s H n a : ℕ}

theorem Ready.sample (h : Ready d x (grid R s H) T n)
    (he : ε ∈ Ioc (0:ℝ) (mesh x n))
    (hx : Point x) (hy : Point y) (ha : Agree n x y)
    (hd : |x-y| ≤ 8*radius x n T) (hi : a ≤ n) (hp : Watch.Sampled y ε a P) :
    |gaussMap^[a] x-P| ≤ 64*radius x n T*Q x a^2 := by
  have hv := positive x n
  have hu := radius_pos x n h.pos
  have ht := he.1
  rw [Watch.Sampled,m,← neg_mul,neg_mul_neg,two_mul,exp_add,exp_log ht,abs_sub_comm] at hp
  have h₁ : ε*ε ≤ radius x n T := by
    refine (mul_le_mul he.2 (he.2.trans h.tiny) ht.le hv.le).trans_eq ?_
    rw [radius,mul_one_div]
  have h₂ := (gain hx hy (ha.mono hi)).2.trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have h₃ := le_mul_of_one_le_right hu.le (one_le_pow₀ (n := 2) (Q_lower x a))
  linarith only [abs_sub_le (gaussMap^[a] x) (gaussMap^[a] y) P,h₂,hp,h₁,h₃,hu]

theorem Ready.price (h : Ready d x (grid R s H) T n)
    (hR : 1 < R) (hz : Z ≤ top s H) : 32768*exp Z ≤ T^2 := by
  have he := (exp_le_exp.mpr hz).trans (Grid.enough hR (top s H))
  have hv := h.fine.trans (mul_le_mul_of_nonneg_right h.small (sq_nonneg T))
  unfold grid at hv
  linarith only [he,hv,exp_pos Z]

theorem Ready.resolution (h : Ready d x (grid R s H) T n)
    (hR : 1 < R) (hz : Z ≤ top s H) (he : d*mesh x n ≤ ε) :
    2*radius x n T ≤ ε*exp (-Z) := by
  have hh := (exp_le_exp.mpr hz).trans (Grid.enough hR (top s H))
  have hv := h.fine
  unfold grid at hv
  have hp : 2*exp Z ≤ d*T^2 := by linarith only [hh,hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos (-Z)).le)
  rw [radius,exp_neg]
  field_simp [h.pos]
  linarith only [mul_le_mul_of_nonneg_right hp (positive x n).le]

/-- A single exclusion of half-grid boundaries protects both rounding
rules, all coarser precisions and the sum of the unrounded errors. -/
theorem Ready.display (h : Ready d x (grid R s H) T n)
    (hR : 1 < R) (hz : Z ≤ top s H)
    (hc : x ∉ risk (grid R s H) (64*radius x n T) n n)
    (hi : a ≤ n) (hp : |gaussMap^[a] x-P| ≤ 64*radius x n T*Q x a^2) :
    Grid.Coincide R Z (gaussMap^[a] x) P (n-a) := by
  constructor
  · have hu : 512*exp Z ≤ T^2 := by linarith only [h.price hR hz,exp_pos Z]
    refine hp.trans ((decay T x hi).trans ?_)
    rw [exp_neg,inv_eq_one_div]
    field_simp [h.pos]
    linarith only [hu]
  intro m hm
  have hl : 0 < log R := log_pos (by exact_mod_cast hR)
  exact Grid.fixed hR (hm.trans (Nat.ceil_mono (div_le_div_of_nonneg_right hz hl.le)))
    (fun hw => hc ⟨a,hi,Nat.sub_le ..,hw⟩) hp

end
end Tidal.Cluster
