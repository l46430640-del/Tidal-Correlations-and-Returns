import Tidal.Budget.Buffer

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Watch (time)
open Echo (splitAt)

/-- Probe zero uses only the uncorrected clock. Thereafter both sites
skip the same number of marks, without comparing their clocks. -/
def probe (x m p c : ℝ) (j : ℕ) :=
  Alert.start x m (p*log m) + j*stride c m

def limit (p c : ℝ) := ⌈(2*p+4)/c⌉₊

structure Probes (x y m p c : ℝ) (T : ℕ) : Prop where
  sync : ∀ j, probe x m p c j = probe y m p c j
  bounded : T ≤ limit p c
  step : 0 < stride c m
  before : probe x m p c T + stride c m ≤ joint x y

variable {x y ε L p c : ℝ} {T i : ℕ}

theorem Probes.position {m : ℝ} (h : Probes x y m p c T) (hi : i ≤ T) :
    2*log m ≤ probe x m p c i ∧ probe x m p c i + stride c m ≤ joint x y := by
  refine ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr
    ((le_max_left ..).trans (Nat.le_add_right ..))),le_trans ?_ h.before⟩
  unfold probe
  gcongr

/-- The warning w can exceed the stride. For stride one the last
probe is exactly w rounds before the earlier of the two splits. -/
theorem schedule {w : ℕ} (hc : 0 < c) (hL : 0 ≤ L) (hl : L+5 ≤ log (m ε))
    (hx : Point x) (hy : Point y) (hs : Watch.ScalePair x y ε L)
    (hd : differs x y (gap x y)) (hn : Agree (splitAt x y) x y)
    (ht : time x (splitAt x y) ≤ m ε+L)
    (he : 2*log (m ε)+(w:ℝ) ≤ joint x y) (hw : stride c (m ε) ≤ w)
    (hf : ∀ a ≤ joint x y, 2*log (m ε) ≤ a → joint x y < a+w+stride c (m ε) →
       Buffer x y (p*log (m ε)) (L+5) a) :
    ∃ T, Probes x y (m ε) p c T ∧
      probe x (m ε) p c T+w ≤ joint x y ∧
      joint x y < probe x (m ε) p c T+w+stride c (m ε) := by
  let k := joint x y
  let r := stride c (m ε)
  let M := p*log (m ε)
  let b := Alert.start x (m ε) M
  have hm : 0 < log (m ε) := by linarith
  have hr : 0 < r := Nat.ceil_pos.mpr (mul_pos hc hm)
  have h₁ : w ≤ k := Nat.cast_le.mp (show (w:ℝ) ≤ k by linarith)
  have h₂ : k ≤ splitAt x y := min_le_right ..
  have h₃ : k ≤ gap x y := min_le_left ..
  have he' : 2*log (m ε) ≤ ((k-w:ℕ):ℝ) := by rw [Nat.cast_sub h₁]; linarith
  have hb : b ≤ k-w :=
    (hf _ (Nat.sub_le k w) he' (by omega)).start hx hy hs hd
      (hn.mono (by omega)) (by omega) he'
  let T := (k-w-b)/r
  have ht₁ : T*r ≤ k-w-b := Nat.div_mul_le_self ..
  have ht₂ : k-w-b < (T+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self T)
  rw [Nat.add_mul,one_mul] at ht₂
  have hh : probe x (m ε) p c T+w ≤ joint x y := by
    change b+T*r+w ≤ k
    omega
  refine ⟨T,⟨fun j => ?_,?_,hr,le_trans (Nat.add_le_add_left hw _) hh⟩,hh,?_⟩
  · have hu : Alert.tick x (m ε-M) ≤ splitAt x y :=
      le_trans (show Alert.tick x (m ε-M) ≤ b from le_max_right ..) (by omega)
    rw [probe,probe,Alert.start,Alert.start,Alert.tick_same hn hu]
  · have hq : Alert.tick x (m ε-M) ≤ b := le_max_right ..
    have hn' : b ≤ splitAt x y := by omega
    have hu : m ε-M ≤ time x b := ((Alert.tick_first x _).1).trans
      (mul_le_mul_of_nonneg_left (log_le_log (Q_pos _ _) (Q_mono x hq)) two_pos.le)
    have hj := Echo.gain x hn'
    have hi : (T:ℝ)*r ≤ (splitAt x y:ℝ)-b := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show T*r+b ≤ splitAt x y by omega)
    have hh : c*log (m ε) ≤ r := Nat.le_ceil _
    have hz : (T:ℝ)*c*log (m ε) ≤ (2*p+4)*log (m ε) := by
      unfold M at hu
      linarith only [hu,hi,ht,hj,hl,hL,Entropy.log_bounds.2,
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) T),
        mul_le_mul_of_nonneg_right Entropy.log_bounds.1
          (sub_nonneg.mpr (Nat.cast_le.mpr hn' : (b:ℝ) ≤ splitAt x y))]
    exact Nat.cast_le.mp (((le_div_iff₀ hc).mpr
      ((mul_le_mul_iff_left₀ hm).mp hz)).trans (Nat.le_ceil _))
  change k < b+T*r+w+r
  omega


/-- For a coarse grid the uniform formula reduces to the original
power law, with an explicit bounded number of probes. -/
theorem sparse {m : ℝ} {j : ℕ} (hl : 12 ≤ log m)
    (ht : Resolution.count j ≤ log m) (hp : price (Resolution.count j) ≤ p) :
    let t := Resolution.count j
    let W := 3*stride (1/t) m
    (W:ℝ) ∈ Icc 1 (log m) ∧ reading m W ≤ p*log m := by
  intro t W
  let z := log m/t
  have ht' : 4 ≤ t := scale j
  have hv : 0 < t := by linarith
  have hm : 0 < log m := hv.trans_le ht
  have hz : 1 ≤ z := (one_le_div hv).mpr ht
  have hu := zero_lt_one.trans_le hz
  have ha : stride (1/t) m = ⌈z⌉₊ := by rw [stride,one_div,inv_mul_eq_div]
  have hw : (W:ℝ) = 3*⌈z⌉₊ := by unfold W; rw [ha]; push_cast; rfl
  have h₁ : z ≤ (W:ℝ) := by linarith only [hw,hz,Nat.le_ceil z]
  have h₂ := Nat.ceil_lt_add_one hu.le
  have h₃ : (W:ℝ) ≤ 6*z := by linarith only [hz,hw,h₂]
  have h₄ : log (log m) ≤ log t+z := by
    have h := log_le_sub_one_of_pos hu
    unfold z at h ⊢
    rw [log_div hm.ne' hv.ne'] at h
    linarith
  have h₅ : 2*log m+256*(z*log t) ≤ p*log m := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hp hm.le)
    unfold price z t
    ring
  have h₆ : log (log m/W) ≤ log t := by
    refine log_le_log (div_pos hm (hu.trans_le h₁)) ((div_le_iff₀ (hu.trans_le h₁)).mpr ?_)
    exact (div_le_iff₀' hv).mp h₁
  have hc : 1 ≤ log t := (Resolution.log_count _).le
  refine ⟨⟨hz.trans h₁,?_⟩,?_⟩
  · linarith only [hl,hw,h₂,(le_div_iff₀ hv).mp (le_refl z),mul_le_mul_of_nonneg_right ht' hu.le]
  unfold reading
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_right h₆ (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans hc),
    le_mul_of_one_le_right hu.le hc,le_mul_of_one_le_left (zero_le_one.trans hc) hz]

end
end Tidal.Budget
