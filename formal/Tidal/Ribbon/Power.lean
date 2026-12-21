import Tidal.Ribbon.Spread

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ribbon
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave
open scoped ENNReal
variable {C L a b d δ t s u T r A p : ℝ} {x y z : State} {U : Set State}
  {v w : Screen} {D : Datum} {K : Set Datum} {m : ℕ}

def rate (L : ℝ) := log 2/(2*L)
def index (L T : ℝ) := ⌊T/(2*L)⌋₊

theorem index_top (hl : 0 < L) : Tendsto (index L) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (by positivity : 0 < 2*L))

theorem index_bound (hl : 0 < L) (ht : 2*L ≤ T) : L*width (index L T) ≤ T := by
  have hv : 0 < T := by linarith
  have hm := (le_div_iff₀ (by positivity : 0 < 2*L)).mp
    (Nat.floor_le (show 0 ≤ T/(2*L) by positivity))
  unfold width index
  linarith

theorem geometric (L T : ℝ) :
    (1/2:ℝ)^index L T ≤ 2*exp (-rate L*T) := by
  have hd := log_pos (show (1:ℝ) < 2 by norm_num)
  have hm : T/(2*L) < index L T+1 := Nat.lt_floor_add_one _
  have hs : rate L*T ≤ (index L T+1)*log 2 :=
    (show rate L*T = T/(2*L)*log 2 by unfold rate; ring).trans_le
      (mul_le_mul_of_nonneg_right hm.le hd.le)
  have he : exp (-log 2) = 1/2 := by rw [exp_neg,exp_log two_pos,one_div]
  rw [← he,← exp_nat_mul,show 2*exp (-rate L*T) = exp (log 2+ -rate L*T) by
    rw [exp_add,exp_log two_pos],exp_le_exp]
  linarith only [hs]

def price (a r C L : ℝ) := 4*cost C L/weight a r C

theorem Bounds.weight_pos (h : Bounds a b C) (w : Width a b C r) : 0 < weight a r C := by
  have hc := one_pos.trans_le h.heat
  have ha := h.speed
  have hr := w.radius
  unfold weight
  positivity

theorem power (h : Bounds a b C) (w : Width a b C r) (hl : 1 ≤ L)
    (hd : 16 ≤ δ*L) (hu : δ ≤ 1) :
    ∀ᶠ T in atTop, ∀ K : Set Datum, MeasurableSet K →
      (∀ D ∈ K, Fits a C D ∧ ¬Balanced δ (launch T D)) →
      volume K ≤ ENNReal.ofReal (price a r C L*exp (-rate L*T)) := by
  have hl' := one_pos.trans_le hl
  have hn : Tendsto threshold atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (width_top.const_mul_atTop_of_neg (by norm_num : (-8:ℝ)<0))
  filter_upwards [eventually_ge_atTop (2*L),
    (hn.comp (index_top hl')).eventually (gt_mem_nhds h.mass)] with T ht hm K hK hk
  have hw := h.weight_pos w
  have hc := one_pos.trans_le h.heat
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top).mp
  apply le_trans (fixed h w hl hd hu hm (index_bound hl' ht) hK hk)
  rw [← ENNReal.ofReal_mul hw.le,price,← mul_assoc (weight a r C),mul_div_cancel₀ _ hw.ne']
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left (geometric L T)
    (show 0 ≤ cost C L by unfold cost; positivity)]

end
end Tidal.Ribbon
