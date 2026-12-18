import Tidal.Budget.Probes
import Tidal.Assembly.Adaptive

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX Entropy Deviation Crossover Letter
open Echo (splitAt)
open Alert (Value Rounded Found accepts)

/-- Finite test on a pair of real numbers. Only the last successful
pair is needed for the two offsets. -/
structure Protocol (A C d B η x y ε p c : ℝ) (T : ℕ) : Prop extends
    Probes x y (m ε) p c T where
  precision : p*log (m ε) ≤ 2*m ε
  windows : ∀ i ≤ T, ∃ K, Alert.Window A C d B η x y ε K (probe x (m ε) p c i)
  stable : ∃ H ≥ 5, Buffer x y (p*log (m ε)) H (probe x (m ε) p c T)

variable {A C d B η x y ε p c M H K : ℝ} {T a : ℕ}

theorem certifies (h : ∀ z ∈ ({x,y} : Set ℝ), ∀ v, |v-gaussMap^[a] z| ≤ 8*exp (-M) →
    Watch.Horizon.Matches (gaussMap^[a] z) v (max (gap x y) (splitAt x y)-a))
    (w : Alert.Window A C d B η x y ε K a) (hm : M ≤ 2*m ε)
    (ha : a ≤ joint x y) {r s : ℝ}
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    accepts M r s := by
  have h₁ (z) (hz : z ∈ ({x,y} : Set ℝ)) (v) (hv : Rounded A C d B η z M a v) :
      Alert.certain v (4*exp (-M)) (max (gap x y) (splitAt x y)-a) := by
    exact Alert.certain.of_bound (w.rounded hm hz hv) fun u hu =>
      h z hz u (by linarith only [hu])
  have hu := h₁ x (by simp) r hr
  have hv := h₁ y (by simp) s hs
  have hx := w.rounded hm (by simp) hr
  have hy := w.rounded hm (by simp) hs
  obtain ⟨hg,hn⟩ := le_min_iff.mp ha
  exact ⟨gap x y-a,splitAt x y-a,
    (Alert.found_iff w.bits hg hx hy).mpr ⟨hu.prefix (by omega),hv.prefix (by omega),
      Nat.add_sub_of_le hg⟩,
    (Alert.found_iff w.digits hn hx hy).mpr ⟨hu.prefix (by omega),hv.prefix (by omega),
      Nat.add_sub_of_le hn⟩⟩

private theorem certify (h : Buffer x y M H a) (hH : 5 ≤ H)
    (w : Alert.Window A C d B η x y ε K a) (hm : M ≤ 2*m ε)
    (ha : a ≤ joint x y) {r s : ℝ}
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    accepts M r s := by
  refine certifies ?_ w hm ha hr hs
  intro z hz v hv
  apply h z hz
  rw [sub_eq_add_neg H,exp_add]
  have he : 8 ≤ exp H := by
    have hh := add_one_le_exp (H/2)
    rw [← add_halves H,exp_add]
    nlinarith
  linarith only [hv,mul_le_mul_of_nonneg_right he (exp_pos (-M)).le]

/-- At the last scheduled round the pair by itself always certifies
both offsets, even if an earlier probe has already succeeded. -/
theorem Protocol.last (h : Protocol A C d B η x y ε p c T)
    (ha : a = probe x (m ε) p c T) {M r s : ℝ} (he : p*log (m ε) = M)
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s) :
    Found Prod.fst r s (4*exp (-M)) (gap x y-a) ∧
    Found Prod.snd r s (4*exp (-M)) (splitAt x y-a) := by
  subst a M
  obtain ⟨H,hH,hv⟩ := h.stable
  obtain ⟨_,w⟩ := h.windows T le_rfl
  have hi := (Nat.le_add_right ..).trans h.before
  obtain ⟨j,k,hj,hk⟩ := certify hv hH w h.precision hi hr hs
  obtain ⟨hu,hv⟩ := w.check h.precision hi hr hs hj hk
  rw [← hu,← hv,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  exact ⟨hj,hk⟩

/-- Probe labels are local. The tested centers may have different
matrix errors, launch velocities, sampling times and rounding errors
in every round. There is no need to sample beyond the first success. -/
theorem Protocol.predict (h : Protocol A C d B η x y ε p c T)
    (r s : ℕ → ℝ)
    (hs : ∀ i ≤ T, Rounded A C d B η x (p*log (m ε)) (probe x (m ε) p c i) (r i) ∧
      Rounded A C d B η y (p*log (m ε)) (probe y (m ε) p c i) (s i)) :
    let M := p*log (m ε)
    ∃ i ≤ T, First (fun j => accepts M (r j) (s j)) i ∧
      let a := probe x (m ε) p c i
      ∃ j k, Found Prod.fst (r i) (s i) (4*exp (-M)) j ∧
        Found Prod.snd (r i) (s i) (4*exp (-M)) k ∧
        a+j = gap x y ∧ a+k = splitAt x y ∧ stride c (m ε) ≤ j ∧ stride c (m ε) ≤ k ∧
        (∀ w, probe x (m ε) p c T+w ≤ joint x y → w ≤ j ∧ w ≤ k) ∧
        ∀ (g : Weaver.Metric) (b : Logbook A C x) (e : Logbook A C y)
          (f : Axes b) (t : Axes e), Readings g f → Readings g t →
            Scan.Prediction (f.signal g) (t.signal g) a (r i) (s i) (4*exp (-M)) := by
  intro M
  simp only [← h.sync] at hs
  obtain ⟨H,hH,hv⟩ := h.stable
  obtain ⟨_,hw⟩ := h.windows T le_rfl
  have he := certify hv hH hw h.precision ((Nat.le_add_right ..).trans h.before)
    (hs T le_rfl).1 (hs T le_rfl).2
  obtain ⟨i,hi,hf⟩ := first_of_bound (P := fun j => accepts M (r j) (s j)) (a := 0)
    (b := T) (fun _ h => (Nat.not_lt_zero _ h).elim) ⟨T,le_rfl,he⟩
  obtain ⟨j,k,hj,hk⟩ := hf.1
  obtain ⟨_,w⟩ := h.windows i hi.2
  have ha := (h.position hi.2).2
  have ht := (Nat.le_add_right ..).trans ha
  obtain ⟨hg,hn⟩ := w.check h.precision ht (hs i hi.2).1 (hs i hi.2).2 hj hk
  unfold joint at ha
  have hj' : stride c (m ε) ≤ j := by omega
  have hk' : stride c (m ε) ≤ k := by omega
  have hlead (w) (hw : probe x (m ε) p c T+w ≤ joint x y) : w ≤ j ∧ w ≤ k := by
    have h₀ : probe x (m ε) p c i ≤ probe x (m ε) p c T := by
      unfold probe
      gcongr
      exact hi.2
    unfold joint at hw
    omega
  refine ⟨i,hi.2,hf,j,k,hj,hk,hg,hn,hj',hk',hlead,fun g b e f t hb he =>
    ⟨j,k,h.step.trans_le hj',h.step.trans_le hk',hj,hk,fun v u => ?_⟩⟩
  rw [hg,hn,hb.bits,he.bits,hb.digits,he.digits,b.word_eq,e.word_eq,b.digits,e.digits]
  exact ⟨w.bits,w.digits⟩

end
end Tidal.Budget
