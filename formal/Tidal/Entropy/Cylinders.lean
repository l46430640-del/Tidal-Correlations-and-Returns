import Tidal.Entropy.Mean
import BianchiIX.Statistics.GaussContinuous

open Set Filter Topology Real
namespace Tidal.Entropy
noncomputable section
open BianchiIX MeasureTheory

/-! Geometry of the actual cylinder of a phase. All definitions are
total; statements about coding use only irrational points of (0,1). -/

def Point (x : ℝ) := x ∈ Ioo (0:ℝ) 1 ∧ Irrational x
def digit (x : ℝ) (i : ℕ) := ⌊1/gaussMap^[i] x⌋₊
def digits (x : ℝ) (i : ℕ) : ℕ+ := ⟨max 1 (digit x i),by omega⟩
def Q (x : ℝ) (k : ℕ) := (gaussDenoms (digits x) k).1
def len (x : ℝ) (k : ℕ) := gaussPrefixLength (digits x) k
def word (x : ℝ) (k : ℕ) := gaussPrefixWord (digits x) k
def cyl (x : ℝ) (k : ℕ) := gaussCylinder (word x k).val

variable {x y : ℝ}

theorem point_ae : ∀ᵐ x ∂phase, Point x :=
  volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
    (ae_gaussMeasure_mem_unit.and ae_gaussMeasure_irrational)

theorem Point.iter (hx : Point x) (k : ℕ) : Point (gaussMap^[k] x) :=
  gaussMap_iterate_mem_irrational_unit hx.1 hx.2 k

theorem digit_code (a : ℕ → ℕ+) (i : ℕ) : digit (gaussCode a) i = (a i : ℕ) := by
  rw [digit,gaussMap_iterate_code,← Int.floor_toNat,gaussCode_digit]
  simp [shiftDigits]

theorem digits_code (a : ℕ → ℕ+) : digits (gaussCode a) = a := by
  funext i
  apply PNat.eq
  simp only [digits,digit_code,max_eq_right (show 1 ≤ (a i : ℕ) from (a i).pos)]
  rfl

theorem Point.code (hx : Point x) : gaussCode (digits x) = x := by
  obtain ⟨a,rfl⟩ := exists_gaussCode_of_irrational hx.1 hx.2
  rw [digits_code]

theorem Point.nat_digit (hx : Point x) (i : ℕ) : (Entropy.digits x i : ℕ) = digit x i := by
  rw [← hx.code,digit_code,digits_code]

theorem Point.reciprocal (hx : Point x) (i : ℕ) :
    1/gaussMap^[i] x = digit x i + gaussMap^[i+1] x := by
  rw [← hx.code,digit_code,gaussMap_iterate_code,gaussCode_reciprocal,shiftDigits_add,
    gaussMap_iterate_code]
  simp [shiftDigits]

theorem Point.mem (hx : Point x) (k : ℕ) : x ∈ cyl x k := by
  nth_rw 2 [← hx.code]
  exact gaussCode_mem_cylinder (digits x) k

theorem Point.prefix (hx : Point x) (k : ℕ) : gaussWord (word x k).val (gaussMap^[k] x) = x := by
  rw [← hx.code,gaussMap_iterate_code,word,digits_code]
  exact (gaussCode_prefix _ _).symm

theorem Point.eq_word (hx : Point x) {k : ℕ} {w : GaussWords k} (hw : x ∈ gaussCylinder w.val) :
    word x k = w := by
  by_contra hn
  exact disjoint_left.mp (gaussWords_disjoint k hn) (hx.mem k) hw

theorem Q_lower (x : ℝ) (k : ℕ) : 1 ≤ Q x k := (gaussDenoms_bounds _ _).1
theorem Q_pos (x : ℝ) (k : ℕ) : 0 < Q x k := zero_lt_one.trans_le (Q_lower _ _)
theorem len_pos (x : ℝ) (k : ℕ) : 0 < len x k := gaussPrefixLength_pos _ _
theorem length (x : ℝ) (k : ℕ) : volume (cyl x k) = ENNReal.ofReal (len x k) :=
  volume_gaussCylinder_prefix _ _

theorem mdigit (k : ℕ) : Measurable fun x => digit x k :=
  (measurable_const.div (measurable_gaussMap.iterate k)).nat_floor

theorem mdenoms (k : ℕ) : Measurable fun x => gaussDenoms (digits x) k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hm : Measurable fun x => (digits x k : ℝ) :=
      (measurable_of_countable (f := Nat.cast (R := ℝ))).comp
        ((measurable_const (a := 1)).max (mdigit k))
    exact ((hm.mul ih.fst).add ih.snd).prodMk ih.fst

theorem mQ (k : ℕ) : Measurable fun x => Q x k := (mdenoms _).fst
theorem mlen (k : ℕ) : Measurable fun x => len x k :=
  measurable_const.div ((mQ _).mul ((mQ _).add (mdenoms k).snd))

theorem len_bounds (x : ℝ) (k : ℕ) :
    1/(2*Q x k^2) ≤ len x k ∧ len x k ≤ 1/Q x k^2 := by
  have hp := Q_pos x k
  obtain ⟨_,hn,he⟩ := gaussDenoms_bounds (digits x) k
  change 1/(2*Q x k^2) ≤ 1/(Q x k*(Q x k+_)) ∧ 1/(Q x k*(Q x k+_)) ≤ _
  change (gaussDenoms (digits x) k).2 ≤ Q x k at he
  exact ⟨one_div_le_one_div_of_le (by positivity) (by nlinarith),
    one_div_le_one_div_of_le (by positivity) (by nlinarith)⟩

theorem Point.exact (hx : Point x) (k : ℕ) :
    sum x k = 2*log (gaussDenom (digits x) k (gaussMap^[k] x)) := by
  unfold sum
  induction k with
  | zero => simp [birkhoffSum,gaussDenom,gaussDenoms]
  | succ k ih =>
    have hd : (digits x k : ℝ) + gaussMap^[k+1] x = 1/gaussMap^[k] x := by
      rw [hx.reciprocal]
      exact congrArg (fun d : ℕ => (d:ℝ)+gaussMap^[k+1] x) (hx.nat_digit k)
    have hp := (hx.iter k).1.1
    rw [birkhoffSum_succ,ih,gaussDenom_succ _ _ (hx.iter (k+1)).1.1.le,
      gaussInv,hd,one_div_one_div,log_mul (gaussDenom_pos _ _ hp.le).ne'
        (by positivity),one_div,log_inv,cost]
    ring

theorem Point.logQ (hx : Point x) (k : ℕ) :
    2*log (Q x k) ≤ sum x k ∧ sum x k ≤ 2*log (Q x k)+2*log 2 := by
  have hr := (hx.iter k).1
  obtain ⟨_,hn,he⟩ := gaussDenoms_bounds (digits x) k
  have hq := Q_pos x k
  have hv : gaussDenom (digits x) k (gaussMap^[k] x) ≤ Q x k*2 := by
    unfold gaussDenom Q
    nlinarith [hr.2]
  have hl : Q x k ≤ gaussDenom (digits x) k (gaussMap^[k] x) :=
    le_add_of_nonneg_right (mul_nonneg hn hr.1.le)
  rw [hx.exact]
  constructor
  · exact mul_le_mul_of_nonneg_left (log_le_log hq hl) (by norm_num)
  have hu := log_le_log (hq.trans_le hl) hv
  rw [log_mul hq.ne' (by norm_num)] at hu
  linarith

theorem log_len (x : ℝ) (k : ℕ) :
    2*log (Q x k) ≤ -log (len x k) ∧ -log (len x k) ≤ 2*log (Q x k)+log 2 := by
  obtain ⟨hl,hu⟩ := len_bounds x k
  have hq := Q_pos x k
  have ha := log_le_log (by positivity) hl
  have hb := log_le_log (len_pos _ _) hu
  rw [one_div,log_inv,log_mul (by norm_num) (by positivity),log_pow] at ha
  rw [one_div,log_inv,log_pow] at hb
  norm_num at ha hb
  constructor <;> linarith

theorem Point.information (hx : Point x) (k : ℕ) : |-log (len x k)-sum x k| ≤ log 2 := by
  have h := gaussPrefix_density_bounds (digits x) k (Ioo_subset_Icc_self (hx.iter k).1)
  have hp := gaussDenom_pos (digits x) k (hx.iter k).1.1.le
  rw [abs_deriv_gaussWord_prefix _ _ (hx.iter k).1.1.le] at h
  have hl := len_pos x k
  have h1 := log_le_log (by change 0 < 1/2*len x k; positivity) h.1
  have h2 := log_le_log (by positivity) h.2
  unfold len at hl
  rw [log_mul (by norm_num) hl.ne',one_div,log_inv,one_div,log_inv,log_pow] at h1
  rw [log_mul (by norm_num) hl.ne',one_div,log_inv,log_pow] at h2
  rw [abs_le,hx.exact]
  unfold len
  push_cast at h1 h2
  constructor <;> linarith

theorem Q_step (x : ℝ) (k : ℕ) :
    Q x k ≤ Q x (k+1) ∧ Q x (k+1) ≤ ((digits x k : ℝ)+1)*Q x k := by
  have h := (gaussDenoms_bounds (digits x) (k+1)).2.2
  refine ⟨h,?_⟩
  unfold Q
  rw [gaussDenoms]
  linarith only [(gaussDenoms_bounds (digits x) k).2.2]

theorem Q_mono (x : ℝ) : Monotone (Q x) :=
  monotone_nat_of_le_succ fun k => (Q_step x k).1

theorem Q_double (x : ℝ) (k : ℕ) : 2*Q x k ≤ Q x (k+2) := by
  have h : (1:ℝ) ≤ (digits x (k+1) : ℝ) :=
    by exact_mod_cast (digits x (k+1)).pos
  change _ ≤ (digits x (k+1) : ℝ)*Q x (k+1)+Q x k
  linarith only [(Q_step x k).1,le_mul_of_one_le_left (Q_pos x (k+1)).le h]

theorem Q_growth (x : ℝ) (k l : ℕ) : 2^l*Q x k ≤ Q x (k+2*l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ]
    linarith only [ih,Q_double x (k+2*l)]

theorem len_mono (x : ℝ) : Antitone (len x) := by
  apply antitone_nat_of_succ_le
  intro k
  have h : cyl x (k+1) ⊆ cyl x k := by
    apply gaussCylinder_subset_of_prefix
    · apply digitPrefix_positive
    · change digitPrefix (digits x) k <+: digitPrefix (digits x) (k+1)
      rw [digitPrefix_add]
      exact List.prefix_append ..
  have hv := measure_mono (μ := volume) h
  rwa [length,length,ENNReal.ofReal_le_ofReal_iff (len_pos _ _).le] at hv

def Typical (x : ℝ) := Point x ∧ Tendsto (fun k : ℕ => sum x k/k) atTop (𝓝 h)

theorem typical_ae : ∀ᵐ x ∂phase, Typical x := point_ae.and typical

theorem bounded_change {f g : ℕ → ℝ} {C a : ℝ} (hb : ∀ k, |g k-f k| ≤ C)
    (hf : Tendsto (fun k : ℕ => f k/k) atTop (𝓝 a)) :
    Tendsto (fun k : ℕ => g k/k) atTop (𝓝 a) := by
  have hl := (tendsto_const_div_atTop_nhds_zero_nat C)
  have he : Tendsto (fun k : ℕ => (g k-f k)/k) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun k => ?_) hl
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (show 0 ≤ (k:ℝ) by positivity)]
    exact div_le_div_of_nonneg_right (hb k) (by positivity)
  simpa only [zero_add,← add_div,sub_add_cancel] using he.add hf

theorem Typical.lyapunov (hx : Typical x) : Tendsto (fun k : ℕ => 2*log (Q x k)/k) atTop (𝓝 h) :=
  bounded_change (C := 2*log 2) (fun k => by
    rw [abs_le]
    constructor <;> linarith [(hx.1.logQ k).1,(hx.1.logQ k).2,log_two_pos]) hx.2

theorem Typical.information (hx : Typical x) :
    Tendsto (fun k : ℕ => -log (len x k)/k) atTop (𝓝 h) :=
  bounded_change hx.1.information hx.2

end
end Tidal.Entropy
