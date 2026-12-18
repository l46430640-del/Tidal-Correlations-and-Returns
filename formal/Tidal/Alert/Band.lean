import Tidal.Alert.Ruler

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy Crossover
open Watch (time)
open Echo (splitAt)

variable {A C d B η x y ε K M p q r s : ℝ} {a j : ℕ}
  {α : Type} {f : Bool × ℕ → α}

/-- Keep just one number from each observation, with the full rounding
allowance, after choosing the launch, frame and sampling time. -/
def Rounded (A C d B η x M : ℝ) (a : ℕ) (r : ℝ) :=
  ∃ P, Value A C d B η x a P ∧ |r-P| ≤ exp (-M)

def accepts (M r s : ℝ) :=
  ∃ j k, Found Prod.fst r s (4*exp (-M)) j ∧ Found Prod.snd r s (4*exp (-M)) k

def start (x m M : ℝ) := max ⌈2*log m⌉₊ (tick x (m-M))

theorem Found.shrink (h : Found f p q r j) (hs : 0 ≤ s) (hr : s ≤ r) :
    Found f p q s j := by
  have e (v) (hv : certain v r j) : certain v s j :=
    (certain_iff hs).mpr fun z hz => (certain_iff (hs.trans hr)).mp hv z (hz.trans hr)
  exact ⟨e _ h.1,e _ h.2.1,h.2.2⟩

theorem Window.rounded (w : Window A C d B η x y ε K a) (hm : M ≤ 2*m ε)
    {z : ℝ} (hz : z ∈ ({x,y} : Set ℝ)) (hr : Rounded A C d B η z M a r) :
    |r-gaussMap^[a] z| ≤ 4*exp (-M) := by
  obtain ⟨P,hP,hr⟩ := hr
  have hs := (w.samples z hz P hP).trans (exp_le_exp.mpr (neg_le_neg hm))
  linarith only [hs,hr,exp_pos (-M),abs_sub_le r P (gaussMap^[a] z)]

theorem Window.check (w : Window A C d B η x y ε K a) (hm : M ≤ 2*m ε)
    (ha : a ≤ min (gap x y) (splitAt x y))
    (hr : Rounded A C d B η x M a r) (hs : Rounded A C d B η y M a s)
    {k : ℕ} (hj : Found Prod.fst r s (4*exp (-M)) j)
    (hk : Found Prod.snd r s (4*exp (-M)) k) :
    a+j = gap x y ∧ a+k = splitAt x y := by
  obtain ⟨hg,hn⟩ := le_min_iff.mp ha
  have h₁ := w.rounded hm (by simp) hr
  have h₂ := w.rounded hm (by simp) hs
  exact ⟨((found_iff w.bits hg h₁ h₂).mp hj).2.2,
    ((found_iff w.digits hn h₁ h₂).mp hk).2.2⟩

/-- Lower and upper triggers are functions of the *same local counts*
on both sides. The start of the test requires no fitted constant. -/
structure Band (A C d B η x y ε M K : ℝ) : Prop where
  range : 0 < M ∧ M ≤ m ε
  low : lower y (m ε) M K = lower x (m ε) M K
  high : upper y (m ε) M K = upper x (m ε) M K
  sync : start y (m ε) M = start x (m ε) M
  inside : start x (m ε) M ∈ Icc (lower x (m ε) M K) (upper x (m ε) M K)
  width : (upper x (m ε) M K - lower x (m ε) M K : ℝ) ≤ 16*K*log (m ε)
  leads : ∀ i ∈ Icc (lower x (m ε) M K) (upper x (m ε) M K),
    Lead x (m ε) M K (gap x y) i ∧ Lead x (m ε) M K (splitAt x y) i
  overlap : ∀ i < lower x (m ε) M K, 2*log (m ε) ≤ i → Common A C d B η x y M i
  bits : split Prod.fst x y (gap x y)
  digits : split Prod.snd x y (splitAt x y)
  success : let a := upper x (m ε) M K
            ∀ r s, Rounded A C d B η x M a r → Rounded A C d B η y M a s →
              Found Prod.fst r s (4*exp (-M)) (gap x y-a) ∧
              Found Prod.snd r s (4*exp (-M)) (splitAt x y-a)
  check : ∀ i ≤ upper x (m ε) M K, 2*log (m ε) ≤ i →
    ∀ r s, Rounded A C d B η x M i r → Rounded A C d B η y M i s →
    ∀ j k, Found Prod.fst r s (4*exp (-M)) j → Found Prod.snd r s (4*exp (-M)) k →
      i+j = gap x y ∧ i+k = splitAt x y

theorem Ruler.band (h : Ruler A C d B η x y ε K)
    (hM : 32*K*log (m ε) ≤ M) (hm : M ≤ m ε) :
    Band A C d B η x y ε M K := by
  obtain ⟨ha,hi,hw,hg⟩ := h.bits.bracket hM hm
  have hn := (h.digits.bracket hM hm).2.2.2
  let a := upper x (m ε) M K
  have ht : a < splitAt x y := (hn a ⟨hi,le_rfl⟩).early
  have hb : a < gap x y := (hg a ⟨hi,le_rfl⟩).early
  have hk := h.bits.positive
  have hl := h.bits.large
  have hK : 0 < K := by linarith
  have hp : K ≤ K*log (m ε) := le_mul_of_one_le_right hK.le hl
  have hu : 0 < M := by linarith
  have hs : tick x (m ε-M) ≤ a := tick_mono x (by linarith)
  obtain ⟨H,hH,he⟩ := h.readings
  have w := he a ha ht.le
  refine ⟨⟨hu,hm⟩,tick_same h.agree (hi.trans ht.le),tick_same h.agree ht.le,
    by rw [start,start,tick_same h.agree (hs.trans ht.le)],
    ⟨(tick_mono x (show m ε-M-K ≤ m ε-M by linarith)).trans (le_max_right ..),
      max_le (Nat.ceil_le.mpr ha) hs⟩,hw,fun i h' => ⟨hg _ h',hn _ h'⟩,?_,
    w.bits,w.digits,?_,?_⟩
  · intro i ht' hi'
    have h₁ : time x i < m ε-M-K := lt_of_not_ge ((tick_first x _).2 _ ht')
    exact (he i hi' (ht'.le.trans (hi.trans ht.le))).low M (by linarith)
  · intro _ r s hr hs
    obtain ⟨P,hP,hr⟩ := hr
    obtain ⟨Q,hQ,hs⟩ := hs
    have h₂ : 2*exp (-M) ≤ allowance x ε H a := by
      have ht' : m ε-M+5*K*log (m ε) ≤ time x a := (tick_first x _).1
      rw [allowance,← exp_log two_pos,← exp_add,exp_le_exp]
      linarith only [ht',Entropy.log_bounds.2,hp,hk,
        mul_le_mul_of_nonneg_right hH (zero_le_one.trans hl)]
    have h₃ := (show exp (-M) ≤ 2*exp (-M) by linarith [exp_pos (-M)]).trans h₂
    obtain ⟨hu,hv⟩ := w.both (le_min hb.le ht.le) hP hQ (hr.trans h₃) (hs.trans h₃)
    exact ⟨hu.shrink (by positivity) (by linarith only [h₂]),
      hv.shrink (by positivity) (by linarith only [h₂])⟩
  intro i hi' hi'' r s hr hs j k hj hk
  exact (he i hi'' (hi'.trans ht.le)).check (by linarith) (hi'.trans (le_min hb.le ht.le))
    hr hs hj hk

end
end Tidal.Alert
