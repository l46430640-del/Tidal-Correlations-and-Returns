import Tidal.Assembly.Forecast
import Tidal.Assembly.Pairing

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy Deviation Crossover

/-- Scalar input at the a+1-st bit, obtained from the proper time
signal alone. Counting starts at zero. -/
def Scan.phase (X : ℝ → ℂ) (a : ℕ) :=
  Ranks.decode (X (Scan.time X .late a)).re

/-- Two offsets computed from the same pair of rounded numbers.
Every subsequent choice of markers gives the indicated first splits. -/
def Scan.Prediction (X Y : ℝ → ℂ) (a : ℕ) (r s ρ : ℝ) :=
  ∃ j k, 0 < j ∧ 0 < k ∧
    Alert.Found Prod.fst r s ρ j ∧ Alert.Found Prod.snd r s ρ k ∧
    ∀ i t, First (fun n => Scan.word X i n ≠ Scan.word Y t n) (a+j) ∧
      First (fun n => Scan.lengths X i n ≠ Scan.lengths Y t n) (a+k)

namespace Assembly
variable {A C d B η x y m M : ℝ} {a : ℕ}

theorem Accurate.signals (h : Accurate A C d B η x y m M a)
    {g : Weaver.Metric} {b : Logbook A C x} {e : Logbook A C y}
    {f : Axes b} {t : Axes e} (hb : Readings g f) (he : Readings g t)
    {P Q r s : ℝ} (hp : Alert.Value A C d B η x a P) (hq : Alert.Value A C d B η y a Q)
    (hr : |r-P| ≤ exp (-M)) (hs : |s-Q| ≤ exp (-M)) :
    Scan.Prediction (f.signal g) (t.signal g) a r s (4*exp (-min M (2*m))) := by
  obtain ⟨ha,hg,hn,h₁,h₂⟩ := h
  obtain ⟨hu,hv⟩ := lt_min_iff.mp ha
  refine ⟨_,_,Nat.sub_pos_of_lt hu,Nat.sub_pos_of_lt hv,h₁ _ _ hp hq _ _ hr hs,
    h₂ _ _ hp hq _ _ hr hs,fun i j => ?_⟩
  rw [Nat.add_sub_of_le hu.le,Nat.add_sub_of_le hv.le,hb.bits,he.bits,hb.digits,he.digits,
    b.word_eq,e.word_eq,b.digits,e.digits]
  exact ⟨hg,hn⟩

variable {δ σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- The experimenter knows just the amplitude and which era to sample.
The same two scalar readings suffice for both integer predictions. -/
def OnePair (N : Assembly δ d C σ u S) :=
  ∀ l, ∃ H > 0, ∀ J ≥ H, ∀ᶠ ε in 𝓝[N.changes l] 0,
    let a := ⌈J*log (Crossover.m ε)⌉₊
    ∀ c (x : Rider (Data.first d)) (y : Rider (Data.second d)),
    ∀ (f : Axes (N.west l x)) (t : Axes (N.series l y ε)),
    let g := ((N.model c l).world ε).g
    let X := f.signal g
    let Y := t.signal g
    ∀ r s, |r-Scan.phase X a| ≤ ε → |s-Scan.phase Y a| ≤ ε →
      Scan.Prediction X Y a r s (4*ε)

theorem Aligned.one_pair (h : N.Aligned w) : N.OnePair := by
  intro l
  obtain ⟨H,hH,hJ⟩ := (N.forecast l 0 one_pos).known
  refine ⟨H,hH,fun J hK => ?_⟩
  filter_upwards [hJ J hK,self_mem_nhdsWithin,
    (m_top.mono_left (nhdsWithin_mono 0 (h.full l).2.1)).eventually (eventually_ge_atTop 0)]
    with ε ha he hm a c x y f t g X Y r s hr hs
  have z := h.pairing c l x y
  have h₁ := z.here_all ε f
  have h₂ := z.there_all ε (.inr he) t
  obtain ⟨hp,hq⟩ := (z.bit_images 1 0 (.inr he) a f t).values (.inr he)
  have heq : exp (-Crossover.m ε) = ε := by
    rw [Crossover.m,neg_neg,exp_log ((h.full l).2.1 he)]
  dsimp only [X,Y,g,Scan.phase] at hr hs
  rw [h₁.stamps,Logbook.stamp] at hr
  rw [h₂.stamps,Logbook.stamp] at hs
  have ht := ha.signals (r := r) (s := s) h₁ h₂ hp hq
    (by rw [heq]; exact hr) (by rw [heq]; exact hs)
  rw [min_eq_left (by linarith only [hm] : Crossover.m ε ≤ 2*Crossover.m ε),heq] at ht
  exact ht

end Assembly

end
end Tidal.Letter
