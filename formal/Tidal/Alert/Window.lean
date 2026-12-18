import Tidal.Alert.Fixed
import Tidal.Alert.Together

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy Deviation Crossover Letter Letter.Sensor
open Watch (time Sampled)

/-- Absolute scalar accuracy after the noisy matrix has been read. -/
def allowance (x ε K : ℝ) (a : ℕ) := exp (time x a-m ε-K*log (m ε))

variable {x y ε K B η A C d : ℝ} {a : ℕ}

theorem allowance_eq (x K : ℝ) (a : ℕ) (he : 0 < ε) (hm : 0 < m ε) :
    allowance x ε K a = ε * (Q x a)^2 * (m ε)^(-K) := by
  rw [allowance,Real.rpow_def_of_pos hm, time, two_mul, sub_eq_add_neg, sub_eq_add_neg,
    exp_add,exp_add,exp_add,exp_log (Q_pos _ _), show exp (-m ε) = ε by rw [m,neg_neg,exp_log he]]
  rw [mul_neg,mul_comm (log (m ε))]
  ring

/-- The reported phases separate throughout the common digit cylinder.
Sampling at its very last index is allowed. The tests are protected
through the later of the two splits, even for rational rounded inputs. -/
structure Window (A C d B η x y ε K : ℝ) (a : ℕ) : Prop where
  bits : split Prod.fst x y (gap x y)
  digits : split Prod.snd x y (Echo.splitAt x y)
  samples : ∀ z ∈ ({x,y} : Set ℝ), ∀ P, Value A C d B η z a P → Sampled z ε a P
  noise : exp (-(2*m ε)) ≤ allowance x ε K a
  contrast : ∀ P Q, Value A C d B η x a P → Value A C d B η y a Q →
    exp (time x a-m ε-K) ≤ |P-Q| ∧ |P-Q| ≤ exp (time x a-m ε+K)
  low : ∀ M, time x a+M ≤ m ε-K → Common A C d B η x y M a
  secure : ∀ z ∈ ({x,y} : Set ℝ), ∀ r, |r-gaussMap^[a] z| ≤ 4*allowance x ε K a →
    Watch.Horizon.Matches (gaussMap^[a] z) r (max (gap x y) (Echo.splitAt x y)-a)

theorem Window.certified (h : Window A C d B η x y ε K a)
    {z P r : ℝ} (hz : z ∈ ({x,y} : Set ℝ)) (hp : Value A C d B η z a P)
    (hr : |r-P| ≤ allowance x ε K a) :
    |r-gaussMap^[a] z| ≤ 2*allowance x ε K a ∧
    certain r (2*allowance x ε K a) (max (gap x y) (Echo.splitAt x y)-a) := by
  have hi : |r-gaussMap^[a] z| ≤ 2*allowance x ε K a := by
    rw [two_mul]
    exact (abs_sub_le r P _).trans (add_le_add hr ((h.samples _ hz _ hp).trans h.noise))
  refine ⟨hi,certain.of_bound hi fun u hu => h.secure z hz u ?_⟩
  linarith only [hu]

/-- Test zero counts: if the sample is at the first split the correct
offset for that observable is zero. -/
theorem Window.both (h : Window A C d B η x y ε K a)
    (ha : a ≤ min (gap x y) (Echo.splitAt x y)) {P Q r s : ℝ}
    (hp : Value A C d B η x a P) (hq : Value A C d B η y a Q)
    (hr : |r-P| ≤ allowance x ε K a) (hs : |s-Q| ≤ allowance x ε K a) :
    Found Prod.fst r s (2*allowance x ε K a) (gap x y-a) ∧
    Found Prod.snd r s (2*allowance x ε K a) (Echo.splitAt x y-a) := by
  obtain ⟨hu,hv⟩ := le_min_iff.mp ha
  obtain ⟨h₁,h₂⟩ := h.certified (by simp) hp hr
  obtain ⟨h₃,h₄⟩ := h.certified (by simp) hq hs
  exact ⟨(found_iff h.bits hu h₁ h₃).mpr ⟨h₂.prefix (by omega),h₄.prefix (by omega),
    Nat.add_sub_of_le hu⟩,(found_iff h.digits hv h₁ h₃).mpr
      ⟨h₂.prefix (by omega),h₄.prefix (by omega),Nat.add_sub_of_le hv⟩⟩

-- The diameter of the last common digit cylinder already bounds its clock.
theorem digit_clock {x y L ε : ℝ} (hx : Entropy.Point x) (hy : Entropy.Point y)
    (he : x ≠ y) (hl : Watch.ScalePair x y ε L) (hp : L+5 ≤ m ε) :
    let n := Echo.splitAt x y
    time x n ≤ m ε+L ∧ log (size n) ≤ 2*log (m ε) := by
  intro n
  have h₁ := log_le_log (exp_pos _) (hl.1.trans (Watch.diameter hx hy (Echo.diverge hx hy he).1))
  rw [log_exp] at h₁
  have ht : time x n ≤ m ε+L := by
    unfold time
    linarith only [h₁,(log_len x n).1]
  refine ⟨ht,?_⟩
  have hg := Echo.gain x (Nat.zero_le n)
  rw [show time x 0 = 0 by simp [time,Q,gaussDenoms],Nat.cast_zero] at hg
  have hb : size n ≤ (m ε)^2 := by
    unfold size
    linarith only [mul_le_mul_of_nonneg_left Entropy.log_bounds.1 (Nat.cast_nonneg (α := ℝ) n),
      Entropy.log_bounds.2,hg,ht,hp,sq_nonneg (m ε-2)]
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (size_pos _) hb

variable {δ σ l c : ℝ} {u : Flux.Base} {D : Set ℝ}

/-- The entire digit prefix, including its endpoint, is available
for measuring the phase separation. The bit may already have split. -/
theorem full_window (p : Family δ d C σ l c u D) (hη : 0 < η) (B : ℝ) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0,
      let x := Selection.record u l
      let y := phases u l D ε
      ∀ a : ℕ, 2*log (m ε) ≤ a → a ≤ Echo.splitAt x y →
        Window (u 0) C (Data.margin d) B η x y ε K a := by
  have h := p.selection.law
  obtain ⟨L,hL,hl⟩ := p.scales
  obtain ⟨S,hr,hx,hy⟩ := h.toShared.control
  obtain ⟨J,hJ,hj⟩ := hr.guard
  obtain ⟨H,hH,hh⟩ := h.toShared.first_time
  let K := H+2*J+L+5
  have hk : 0 < K := by unfold K; positivity
  have hm := m_top.mono_left (nhdsWithin_mono 0 h.positive)
  obtain ⟨_,_,hf⟩ := h.locate
  have hw := Sensor.square (u 0) C p.setup.arcs.buffer hη B hr
  refine ⟨K,hk,?_⟩
  filter_upwards [self_mem_nhdsWithin,hh,h.size_first,hm.eventually (eventually_ge_atTop (L+5)),
    hm.eventually (Selection.log_dominated 1 K),h.base.logs.filter_mono (nhdsWithin_mono _ h.positive),
    hf,hw.filter_mono (nhdsWithin_mono _ h.positive)]
    with ε he ht hg hp hb hm' hf hw x y a ha hd
  have hne := sub_ne_zero.mp (abs_pos.mp ((exp_pos _).trans_le (hl ε he).1))
  have ax := hr.point _ hx
  have ay := hr.point _ (hy _ he)
  have hn := Echo.diverge ax ay hne
  have ag := hn.1.mono hd
  have hL' : L+5 ≤ K := by unfold K; linarith
  have same {z} (hz : z ∈ ({x,y} : Set ℝ)) :
      z ∈ S ∧ time x a = time z a := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ⟨hx,rfl⟩
    exact ⟨hy ε he,by rw [time,time,same_Q ag]⟩
  have sampled (z) (hz : z ∈ ({x,y} : Set ℝ)) (P) (hv : Value (u 0) C (Data.margin d) B η z a P) :
      Sampled z ε a P := by
    obtain ⟨g,b,N,⟨h₁,h₂⟩,hN,rfl⟩ := hv
    exact hw a ha (same hz).1 h₁ h₂ N hN
  rw [pow_one] at hb
  refine ⟨hf.2,Echo.firstLength_spec (fun e => hn.2 (congrFun e _)),sampled,
    exp_le_exp.mpr (by linarith only [hb,Watch.time_nonneg x a]),?_,?_,?_⟩
  · intro P Q hP hQ
    obtain ⟨hu,hv,_⟩ := (hl _ he).contrast ax ay ag hL hL' hp
      (sampled x (by simp) _ hP) (sampled y (by simp) _ hQ)
    exact ⟨hu,hv⟩
  · intro M hM
    refine ⟨gaussMap^[a] x,fun z hz P hP => ?_⟩
    have hu := sampled z hz P hP
    rw [abs_sub_comm]
    apply le_trans _ (exp_le_exp.mpr (show time x a-m ε+K ≤ -M by linarith))
    have h₀ : Sampled x ε a (gaussMap^[a] x) := by simp [Sampled]; positivity
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact hu.trans (exp_le_exp.mpr (by linarith only [Watch.time_nonneg x a,hp,hL,hk]))
    exact ((hl ε he).contrast ax ay ag hL hL' hp h₀ hu).2.2.1
  intro z hz R hR
  obtain ⟨hz',heq⟩ := same hz
  let g := gap x y
  let n := Echo.splitAt x y
  obtain ⟨hn₁,hn₂⟩ := digit_clock ax ay hne (hl ε he) hp
  have hc : time z (max g n) ≤ m ε + (H+L)*log (m ε) ∧
      log (size (max g n)) ≤ 2*log (m ε) := by
    rcases le_total n g with hn|hn
    · rw [max_eq_left hn]
      refine ⟨?_,hg⟩
      linarith only [(abs_le.mp (ht z hz)).2,mul_nonneg hL (zero_le_one.trans hm'.1)]
    rw [max_eq_right hn]
    have hq : time z n = time x n := by
      simp only [mem_insert_iff,mem_singleton_iff] at hz
      rcases hz with rfl|rfl
      · rfl
      rw [time,time,same_Q (Echo.diverge ax ay hne).1]
    rw [hq]
    exact ⟨by linarith only [hn₁,mul_nonneg hH (zero_le_one.trans hm'.1),
      mul_le_mul_of_nonneg_left hm'.1 hL],hn₂⟩
  apply hj z hz' _ _ (hd.trans (le_max_right g n))
  apply hR.trans
  have hlog := mul_le_mul_of_nonneg_left hc.2 hJ.le
  rw [allowance,heq,← exp_log (by norm_num : (0:ℝ) < 4),← exp_add,exp_le_exp]
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  unfold K
  linarith only [hc.1,hlog,hm'.1,h₄]

end
end Tidal.Alert

namespace Tidal.Letter

theorem Family.Images.values {δ d C σ l c η B ε P Q : ℝ} {u : Flux.Base}
    {D : Set ℝ} {p : Family δ d C σ l c u D} {a : ℕ}
    (r : p.Images η B ε a P Q) (he : ε = 0 ∨ ε ∈ D) :
    Alert.Value (u 0) C (Data.margin d) B η (Selection.record u l) a P ∧
    Alert.Value (u 0) C (Data.margin d) B η (phases u l D ε) a Q := by
  obtain ⟨_,_,_,_,_,_,_,z,M,N,hM,hN,rfl,rfl⟩ := r
  obtain ⟨hs,ht⟩ := z.sites ε he
  exact ⟨⟨_,_,M,hs,hM,rfl⟩,_,_,N,ht,hN,rfl⟩

end Tidal.Letter
