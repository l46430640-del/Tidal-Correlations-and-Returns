import Tidal.Phase.Eras
import BianchiIX.Statistics.GaussDistortion

open Set Filter Topology BianchiIX
namespace Tidal.Shadow
noncomputable section
open Turn Real

def gain (x : ℝ) := ((1-x)^2+x^2)/(1+x^2)

theorem gain_lower (x : ℝ) : 1/4 ≤ gain x := by
  rw [gain, le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (7*x-4)]

theorem gain_lip {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |gain x-gain y| ≤ 2*|x-y| := by
  have h : |x+y+2*x*y-2| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2]
  have he : gain x - gain y = (x+y+2*x*y-2)*(x-y)/((1+x^2)*(1+y^2)) := by
    unfold gain
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (1+x^2)*(1+y^2))]
  exact (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg x])
    (by linarith [sq_nonneg y]))).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem log_lip {x y : ℝ} (hx : 1/4 ≤ x) (hy : 1/4 ≤ y) :
    |log x - log y| ≤ 4*|x-y| := by
  have aux {a b : ℝ} (ha : 1/4 ≤ a) (hb : 1/4 ≤ b) :
      log a - log b ≤ 4*|a-b| := by
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    rw [← log_div ha'.ne' hb'.ne']
    apply (log_le_sub_one_of_pos (div_pos ha' hb')).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hb']
    linarith only [le_abs_self (a-b),mul_le_mul_of_nonneg_right hb (abs_nonneg (a-b))]
  rw [abs_sub_le_iff]
  exact ⟨aux hx hy, by rw [abs_sub_comm]; exact aux hy hx⟩

theorem gain_eq {H v : ℝ} (hv : 0 < v) (hh : v < H) :
    H*gain (phaseR H v) = H - (v+v*(1-phaseR H v))/2 := by
  obtain ⟨_,_,he⟩ := phase_eq hv hh
  rw [gain, ← mul_div_assoc, div_eq_iff (by positivity)]
  linarith only [he,congrArg (fun z => z*phaseR H v) he]

theorem energy_step {H H' v w d x : ℝ} (hv : 0 < v) (hh : v < H)
    (hw : w < H') (h : Result H H' v w d) (hx : x ∈ Icc (0:ℝ) 1) :
    1/3 ≤ H'/H ∧ |log H' - log H - log (gain x)| ≤
      12*(H'-H+(v+w)/2)/H + 8*|x-phaseR H v| := by
  let l := H'-H+(v+w)/2
  have hH := hv.trans hh
  have hl : 0 ≤ l := h.1
  have hw' : |w-v*(1-phaseR H v)| ≤ 4*l := h.2.2.1
  have hg : 1/3 ≤ H'/H := by
    rw [le_div_iff₀ hH]
    unfold l at hl
    linarith only [hl, hw, hh]
  have hp : 0 < H' := (div_pos_iff_of_pos_right hH).mp (by linarith)
  have hd : |H'/H - gain (phaseR H v)| ≤ 3*l/H := by
    rw [show H'/H - gain (phaseR H v) = (H' - gain (phaseR H v)*H)/H by field_simp,abs_div, abs_of_pos hH, div_le_div_iff_of_pos_right hH,
      mul_comm (gain _), gain_eq hv hh, abs_le]
    rw [abs_le] at hw'
    unfold l at *
    constructor <;> linarith only [hw']
  obtain ⟨h₀,h₁,_⟩ := phase_eq hv hh
  have hc := (abs_sub_le (H'/H) (gain (phaseR H v)) (gain x)).trans
    (add_le_add hd (gain_lip ⟨h₀.le,h₁.le⟩ hx))
  rw [abs_sub_comm (phaseR H v)] at hc
  refine ⟨hg,?_⟩
  rw [← log_div hp.ne' hH.ne']
  exact (log_lip (by linarith only [hg]) (gain_lower _)).trans
    (by unfold l at hc; rw [mul_div_assoc] at hc ⊢; linarith only [hc])

def scale (x : ℝ) := log (1+x^2)

theorem scale_inv {x : ℝ} (hx : 0 < x) : scale (1/x) = scale x - 2*log x := by
  have he : 1+(1/x)^2 = (1+x^2)/x^2 := by field_simp; ring
  rw [scale, he, log_div (by positivity) (by positivity), log_pow]
  norm_num [scale]

theorem log_gain {x : ℝ} (hx : 0 < x) :
    log (gain x) = scale (1/x - 1) - scale (1/x) := by
  have he : gain x = (1+(1/x-1)^2)/(1+(1/x)^2) := by
    unfold gain
    field_simp
    ring
  rw [he, log_div (by positivity) (by positivity)]
  rfl

def reduced (H r : ℕ → ℝ) (k : ℕ) := log (H k) - scale (q r k)
def base (H r : ℕ → ℝ) (k : ℕ) := log (H k) - scale (phase r k)

namespace Regular
variable {r H B : ℕ → ℝ} (h : Regular r)
  (he : ∀ k, |log (H (k+1)) - log (H k) - log (gain (phase r k))| ≤ B k - B (k+1))

include h he in
theorem left_run (i m : ℕ) (hl : ∀ k < m, r (i+k) ≤ 1/2) :
    |reduced H r (i+m) - reduced H r i| ≤ B i - B (i+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hx := he (i+m)
    rw [log_gain (h.exactPhase _).1,
      show 1/phase r (i+m)-1 = q r (i+m+1) by
        change q r (i+m)-1 = _
        rw [h.reciprocal, if_pos (hl _ (by omega))]
        ring] at hx
    rw [← Nat.add_assoc]
    refine (abs_sub_le _ (reduced H r (i+m)) _).trans ?_
    have h1 : |reduced H r (i+m+1) - reduced H r (i+m)| ≤ B (i+m) - B (i+m+1) := by
      unfold reduced q
      unfold q at hx
      rw [abs_le] at hx ⊢
      constructor <;> linarith only [hx]
    linarith only [h1, ih (fun k hk => hl _ (by omega))]

include he in
theorem era_clock (i : ℕ) :
    |base H r (h.next i) - base H r i - 2*log (phase r i)| ≤ B i - B (h.next i) := by
  have hl := h.left_run he i (h.last i) fun _ => h.is_left i
  have hx := he (i+h.last i)
  change |log (H (h.next i)) - _ - _| ≤ _ - B (h.next i) at hx
  rw [log_gain (h.exactPhase _).1,
    show 1/phase r (i+h.last i)-1 = phase r (h.next i) by
      change q r _ - 1 = _
      rw [h.exit]; ring] at hx
  unfold base
  unfold reduced q at hl
  rw [scale_inv (h.exactPhase i).1] at hl
  rw [abs_le] at hx hl ⊢
  constructor <;> linarith only [hx,hl]

include he in
/-- Exact denominator recurrence with a uniform additive error in log energy. -/
theorem clock (i a : ℕ) :
    |base H r (h.enter i a) - base H r i +
      2*log (gaussDenom (h.digits i) a (phase r (h.enter i a)))| ≤
      B i - B (h.enter i a) := by
  induction a with
  | zero => simp [enter,gaussDenom,gaussDenoms]
  | succ a ih =>
    have hh := h.era_clock he (h.enter i a)
    rw [← h.enter_succ] at hh
    have hq : ↑(h.digits i a) + phase r (h.enter i (a+1)) = 1 / phase r (h.enter i a) := by
      rw [h.enter_succ]
      exact (h.strip _).symm
    have hi : gaussInv (h.digits i a) (phase r (h.enter i (a+1))) = phase r (h.enter i a) := by
      rw [gaussInv,hq,one_div,one_div,inv_inv]
    have hx := (h.exactPhase (h.enter i a)).1
    rw [gaussDenom_succ _ _ (h.exactPhase _).1.le, hi,hq,
      log_mul (gaussDenom_pos _ _ hx.le).ne' (by positivity),one_div,log_inv]
    rw [abs_le] at hh ih ⊢
    constructor <;> linarith only [ih, hh]

include he in
theorem clock_Q (i a : ℕ) (hn : 0 ≤ B (h.enter i a)) :
    |log (H (h.enter i a)) - log (H i) + 2*log (gaussDenoms (h.digits i) a).1| ≤
      B i + 3*log 2 := by
  let Q := (gaussDenoms (h.digits i) a).1
  let D := gaussDenom (h.digits i) a (phase r (h.enter i a))
  have hs (k : ℕ) : 0 ≤ scale (phase r k) ∧ scale (phase r k) ≤ log 2 := by
    have hx := h.exactPhase k
    exact ⟨log_nonneg (by linarith [sq_nonneg (phase r k)]),
      log_le_log (by positivity) (by nlinarith [hx.1,hx.2])⟩
  obtain ⟨h0,h1,h2⟩ := gaussDenoms_bounds (h.digits i) a
  have ht := h.exactPhase (h.enter i a)
  have hp : 0 < Q := zero_lt_one.trans_le h0
  have hd : Q ≤ D := le_add_of_nonneg_right (mul_nonneg h1 ht.1.le)
  have hd' : D ≤ 2*Q := by
    unfold D gaussDenom Q
    linarith only [h2, mul_le_mul_of_nonneg_left ht.2.le h1]
  have hb := log_le_log (hp.trans_le hd) hd'
  rw [log_mul (by norm_num) hp.ne'] at hb
  have hu := h.clock he i a
  change |base H r _ - base H r _ + 2*log D| ≤ _ at hu
  unfold base at hu
  change |log _ - _ + 2*log Q| ≤ _
  rw [abs_le] at hu ⊢
  constructor <;> linarith only [hu, hb, hn, log_le_log hp hd, hs i, hs (h.enter i a)]

end Regular

end
end Tidal.Shadow
