import Tidal.Cluster.Size
import Tidal.Resolution.Density
import Tidal.Selection.Powers

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

def budget (c b ε : ℝ) := 2*log (m ε)+c*log (log (m ε))+b

variable {x b c D ε : ℝ} {s n H : ℕ}

theorem mesh_eq (x : ℝ) (n : ℕ) : mesh x n = exp (-Watch.time x n) := by
  rw [mesh,Watch.time,exp_neg,two_mul,exp_add,exp_log (Q_pos ..),sq,one_div]

private theorem compare (hc : c ≤ 2*((s:ℝ)+1)) (hd : 1 ≤ D) (b : ℝ) :
    ∀ᶠ H in atTop, ∀ ε, exp 1 ≤ m ε → m ε ≤ D*batch s H →
      budget c b ε ≤ top s H := by
  let L := log D + 4*(s:ℝ)+6
  let u := max c 0
  have hp := zero_lt_one.trans_le hd
  have hl := log_nonneg hd
  have hL : 0 < L := by unfold L; positivity
  have hu : 0 ≤ u := le_max_right _ _
  have hv := max_le hc (show 0 ≤ 2*((s:ℝ)+1) by positivity)
  filter_upwards [log_top.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp iter_top).eventually
      (eventually_ge_atTop (2*log D+u*log L+b)),eventually_ge_atTop 1]
    with H hH hw hh ε he hm
  have hn : 0 < (batch s H:ℝ) := by exact_mod_cast hh.trans (batch_ge s H)
  have ha := log_le_log ((exp_pos _).trans_le he) hm
  rw [log_mul hp.ne' hn.ne'] at ha
  have hb := log_le_log (exp_pos _) he
  rw [log_exp] at hb
  have h₁ : log (m ε) ≤ L*log H := by
    have ht : log (batch s H) = (4*s+6:ℝ)*log H := by
      rw [batch,Nat.cast_pow,log_pow]; push_cast; rfl
    unfold L
    linarith only [ha,ht,le_mul_of_one_le_right hl hH]
  have hp' := zero_lt_one.trans_le hH
  have h₂ := log_le_log (zero_lt_one.trans_le hb) h₁
  rw [log_mul hL.ne' hp'.ne'] at h₂
  change 2*log D+u*log L+b ≤ log (log (log H)) at hw
  rw [budget,top,log_mul hn.ne' (by positivity),log_pow]
  push_cast
  linarith only [ha,hw,mul_le_mul_of_nonneg_right (le_max_left c 0) (log_nonneg hb),
    mul_le_mul_of_nonneg_left h₂ hu,mul_le_mul_of_nonneg_right hv (log_nonneg hH)]

/-- A fixed fraction of the mesh at any depth in the fast block gives
the same precision bound before the amplitude is chosen. -/
theorem window (hx : Typical x) (hc : c ≤ 2*((s:ℝ)+1)) (b : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ H in atTop, ∀ n ∈ Icc (batch s H) (endAt s H), ∀ p ∈ Icc n (n+(s+1)),
      ∀ ε ∈ Icc (θ*mesh x p) (mesh x p),
        exp 1 ≤ m ε ∧ 2*log (m ε) ≤ n ∧ budget c b ε ≤ top s H := by
  let D := (Entropy.h+1)*(4*s+7:ℝ)-log θ
  have ht := (tendsto_log_atTop.comp (Resolution.denom_top x)).const_mul_atTop two_pos
  have hg := hpos
  have hl := log_nonpos hθ.1.le hθ.2
  have hd : 1 ≤ D := by unfold D; nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hp := zero_lt_one.trans_le hd
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((ht.eventually (eventually_ge_atTop (exp 1))).and
    (hx.lyapunov.eventually_le_const (lt_add_one Entropy.h)))
  filter_upwards [compare hc hd b,eventually_ge_atTop (j+s+1),
    ((tendsto_natCast_atTop_atTop.comp (batch_top s)).const_mul_atTop hp).eventually
      (Selection.log_dominated 1 (2*D))] with H hw hh hu n hn p h ε he
  have hH := hh.trans (batch_ge s H)
  have hb := (hH.trans hn.1).trans h.1
  obtain ⟨ha,ht'⟩ := hj p (by omega)
  rw [mesh_eq] at he
  have hv := mul_pos hθ.1 (exp_pos (-Watch.time x p))
  have h₁ := log_le_log (hv.trans_le he.1) he.2
  have h₂ := log_le_log hv he.1
  rw [log_exp] at h₁
  rw [log_mul hθ.1.ne' (exp_pos _).ne',log_exp] at h₂
  change exp 1 ≤ Watch.time x p at ha
  have hm : exp 1 ≤ m ε := by unfold m; linarith only [h₁,ha]
  have hg' : Watch.time x p ≤ (Entropy.h+1)*(p:ℝ) :=
    (div_le_iff₀ (by exact_mod_cast (show 0 < p by omega) : 0 < (p:ℝ))).mp ht'
  have hn' : (p:ℝ) ≤ (4*s+7:ℝ)*batch s H := by
    have hh : n ≤ (4*s+6)*batch s H := hn.2
    exact_mod_cast (show p ≤ (4*s+7)*batch s H by rw [Nat.succ_mul]; have := h.2; omega)
  have hi : m ε ≤ D*batch s H := by
    unfold m D
    linarith only [hg',h₂,mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ Entropy.h+1),
      le_mul_of_one_le_right (neg_nonneg.mpr hl) (show 1 ≤ (batch s H:ℝ) by
        exact_mod_cast (show 1 ≤ batch s H by omega))]
  refine ⟨hm,?_,hw _ hm hi⟩
  change 2*D*log (D*batch s H)^1 ≤ D*batch s H at hu
  rw [pow_one] at hu
  refine le_trans ?_ (Nat.cast_le.mpr hn.1)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hu,mul_le_mul_of_nonneg_left (log_le_log ((exp_pos _).trans_le hm) hi) hp.le]

end
end Tidal.Cluster
