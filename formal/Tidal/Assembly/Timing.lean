import Tidal.Assembly.Lag
import Tidal.Alert.Ruler
import Tidal.Scale.Limits

open Set Filter Topology Real
namespace Tidal
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Watch (time)
open Echo (splitAt)

namespace Scale

/-- Locate both dates and their common clock from the counts of just one
observer. The input amplitude may be rounded anew at each comparison. -/
def Timing (r : ℕ → ℕ) (g n : ℕ) (ε K : ℝ) :=
  (∀ i ∈ ({min g n,g,n} : Set ℕ), |2*log (denominator r i)-m ε| ≤ K*log (m ε)) ∧
  ∀ e : ℕ → ℝ, (∀ i, |e i-ε| ≤ ε/64) →
    let a := report r e
    First (fun i => 7*width r i ≤ 20*e i) a ∧
    a ∈ Icc (n+1) (n+3) ∧ |(g:ℝ)-a| ≤ K*log (m ε)

variable {x K ε : ℝ} {n g : ℕ}

private theorem span (hi : |time x g-m ε| ≤ K*log (m ε))
    (hj : |time x n-m ε| ≤ K*log (m ε)) :
    (g:ℝ)-n ≤ 4*K*log (m ε)+2 := by
  rcases le_total n g with hle|hle
  · have hn : (n:ℝ) ≤ g := by exact_mod_cast hle
    linarith only [(abs_le.mp hi).2,(abs_le.mp hj).1,Echo.gain x hle,
      mul_le_mul_of_nonneg_left Entropy.log_bounds.1 (sub_nonneg.mpr hn),Entropy.log_bounds.2]
  have hg : (g:ℝ) ≤ n := by exact_mod_cast hle
  linarith only [hg,(abs_nonneg _).trans hi]

theorem Local.timing {s : ℕ → ℕ} (l : Local (digit x) s ε)
    (hn : Echo.firstLength (digit x) s = n) (h : 1 ≤ log (m ε))
    (hg : |time x g-m ε| ≤ K*log (m ε)) (hd : |time x n-m ε| ≤ K*log (m ε)) :
    Timing (digit x) g n ε (4*K+5) := by
  constructor
  · intro i hi
    change |time x i-m ε| ≤ _
    have ht : |time x i-m ε| ≤ K*log (m ε) := by
      simp only [mem_insert_iff,mem_singleton_iff] at hi
      rcases hi with rfl|rfl|rfl
      · rcases le_total g n with he|he
        · rwa [min_eq_left he]
        · rwa [min_eq_right he]
      · exact hg
      · exact hd
    linarith only [ht,h,(abs_nonneg _).trans hg]
  intro e he a
  obtain ⟨hf,hr⟩ := l.varying e he
  rw [hn] at hr
  refine ⟨hf,hr,?_⟩
  have hl : (n:ℝ)+1 ≤ a := by exact_mod_cast hr.1
  have hu : (a:ℝ) ≤ n+3 := by exact_mod_cast hr.2
  rw [abs_le]
  constructor <;> linarith only [h,hl,hu,span hg hd,span hd hg]

end Scale

namespace Letter.Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- Both local decisions on the actual histories. The constants are
fixed before choosing any observer, triad, cut sequence or error. -/
def Timings (N : Assembly δ d C σ u S) :=
  ∀ l, ∃ K > 0, ∀ᶠ ε in 𝓝[N.changes l] 0,
    N.Splits l ε ∧ ∀ c x y (f : Axes (N.west l x)) (t : Axes (N.series l y ε)) j k,
      let G := ((N.model c l).world ε).g
      let r := Scan.lengths (f.signal G) j
      let s := Scan.lengths (t.signal G) k
      let (g,n) := N.positions l ε
      Scale.Timing r g n ε K ∧ Scale.Timing s g n ε K

theorem Aligned.timings (h : N.Aligned w) (hc : N.Precision) : N.Timings := by
  intro l
  let p := N.model 0 l
  obtain ⟨K,hK,h₁⟩ := Alert.ruler p one_pos 0
  obtain ⟨J,hJ,h₂⟩ := p.selection.law.toShared.first_time
  refine ⟨4*(K+J)+5,by linarith,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,h₂] with ε he h₁ h₂
  refine ⟨h.every_split hc he,?_⟩
  let z := N.rate l ε
  have hp := (h.full l).2.1 he
  have hu : z.val-l.val = ε := by rw [N.rate_mem he,add_sub_cancel_left]
  have hd : l.val ≠ z.val :=
    (sub_pos.mp (show 0 < z.val-l.val by rw [hu]; exact hp)).ne
  have hv := hc.chart.localize hc.small l.2 z.2 hd
  have ht := hc.chart.localize hc.small z.2 l.2 hd.symm
  rw [hu,abs_of_pos hp] at hv
  rw [abs_sub_comm,hu,abs_of_pos hp] at ht
  have hs := (hc.chart.separation l.2 z.2 hd).near.swap
  let X := Selection.record u l
  let Y := Selection.record u z
  have hm := h₁.bits.large
  have hn : 0 ≤ log (m ε) := zero_le_one.trans hm
  have hg (v) (hv : v ∈ ({X,Y} : Set ℝ)) :
      |time v (gap X Y)-m ε| ≤ (K+J)*log (m ε) :=
    (h₂ v hv).trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  have hl : |time X (splitAt X Y)-m ε| ≤ (K+J)*log (m ε) :=
    h₁.digits.at_mark.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  have hr : |time Y (splitAt X Y)-m ε| ≤ (K+J)*log (m ε) := by
    have heq : Q X (splitAt X Y) = Q Y (splitAt X Y) := same_Q h₁.agree
    rw [time,← heq]
    exact hl
  intro c x y f t j k
  have hs' := h.pairing c l x y
  have ha := hs'.here_all ε f
  have hb := hs'.there_all ε (.inr he) t
  dsimp only [positions]
  rw [ha.digits,hb.digits,Logbook.digits,Logbook.digits]
  exact ⟨hv.timing rfl hm (hg X (by simp)) hl,ht.timing hs hm (hg Y (by simp)) hr⟩

end Letter.Assembly
end
end Tidal
