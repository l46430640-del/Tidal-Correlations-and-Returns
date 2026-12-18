import Tidal.Solo.Alternative
import Tidal.Scale.Tails
import Tidal.Scale.Frequency

open Set Filter Topology Real
namespace Tidal.Solo
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Scale

variable {A C σ l δ c : ℝ} {E H : Set ℝ} {f : ℝ → ℝ} {n k B : ℕ}

def choices (k B : ℕ) : Finset (List ℕ) := {variant k 3,variant k 4,[4,B,4]}

theorem menu (k : ℕ) (hB : 3 ≤ B) : ∀ p ∈ choices k B, Echo.Legal p := by
  rw [choices,Finset.forall_mem_insert,Finset.forall_mem_insert]
  exact ⟨legal_variant k (by decide),legal_variant k (by decide),by simp [Echo.Legal]; omega⟩

theorem realize (h : Supply A σ l E H f) (hn : Streak.side σ n = -1)
    (hx : gaussMap^[n] (f l) ∈ gaussCylinder [1])
    (hR : Room H c (len (f l) n)) (hd : 2*len (f l) n < δ)
    (hc : 0 < c) (hs : ∀ z ∈ Ioo (0:ℝ) 1,
      gaussWord (variant k 3) z-gaussWord (variant k 4) z ∈ Ioo c (1/50000))
    (hb : 3 ≤ B) (hB : 1/(B:ℝ) < c/1000) (hr : Available f l σ δ H n (choices k B)) :
    Example H δ (fun i => bits (f (l+i))) (fun i => digit (f (l+i))) k n := by
  obtain ⟨z,hz,hi⟩ := hr
  have hx' : 1/2 < gaussMap^[n] (f l) := by
    obtain ⟨t,ht,he⟩ := hx
    rw [← he]
    simp only [gaussWord,gaussInv,Nat.cast_one]
    refine one_div_lt_one_div_of_lt ?_ ?_ <;> linarith [ht.1,ht.2]
  have hu := bounds (k := k) (by decide : 1 ≤ 3) hz
  have hv := bounds (k := k) (by decide : 1 ≤ 4) hz
  have hw := from_left hz hb
  obtain ⟨a,ha,hp,hf⟩ := hi (variant k 3) (by simp [choices]) (by
    rw [hn]; linarith only [hx',hu.2])
  obtain ⟨b,hb',_,hf'⟩ := hi (variant k 4) (by simp [choices]) (by
    rw [hn]; linarith only [hx',hv.2])
  obtain ⟨t,ht,_,hf''⟩ := hi [4,B,4] (by simp [choices]) (by
    rw [hn]; linarith only [hx',hw.2])
  obtain ⟨u,hu',hu₁⟩ := starts (k := k) (by decide : 1 ≤ 3) hz
  obtain ⟨v,hv',hv₁⟩ := starts (k := k) (by decide : 1 ≤ 4) hz
  exact across h hn hR hd ha hb' ht hp.1
    (gaussWord_mem_open_unit _ (legal_variant k (by decide)) hz)
    (gaussWord_mem_open_unit _ (legal_variant k (by decide)) hz)
    (gaussWord_mem_open_unit _ (by simp; omega) hz)
    (hs z hz) hc (by linarith only [hv.1]) ⟨by linarith only [hB,hw.1],hw.2⟩ hf hf' hf''
    (original (h.chart.2.2 _ (h.allowed a ha)).1 hu' hu₁ hf)
    (original (h.chart.2.2 _ (h.allowed b hb')).1 hv' hv₁ hf')
    (by rw [hf,hf']; exact pulse _ _ k hz)

theorem examples {p : Letter.Logbook A C (f l)} (h : Supply A σ l E H f)
    (hp : Letter.Marginal p) (hδ : 0 < δ) (k : ℕ) :
    Letter.Span.frequencyAtLeast
      (Example H δ (fun i => bits (f (l+i))) (fun i => digit (f (l+i))) k)
      (share [1] (by simp [Echo.Legal])) := by
  obtain ⟨c,hc,hⱼ⟩ := separation k
  obtain ⟨B,hB⟩ := exists_nat_gt (max 3 (1000/c))
  obtain ⟨hb,hB⟩ := max_lt_iff.mp hB
  have hb' : 3 ≤ B := (show 3 < B by exact_mod_cast hb).le
  have ht : 1/(B:ℝ) < c/1000 := by
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
    linarith only [(div_lt_iff₀ hc).mp hB]
  refine signed h.point hp h.chart.1 (.inr rfl) _ ⟨0,rfl⟩ ?_
  have hr := Fan.shrink (f l)
  filter_upwards [hr.eventually (translate h.full hc),
    hr.eventually ((eventually_lt_nhds (half_pos hδ)).filter_mono nhdsWithin_le_nhds),
    h.available hδ (menu k hb')] with n hR hd ha hn hx
  exact realize h hn hx hR (by linarith only [hd]) hc hⱼ hb' ht ha

end
end Tidal.Solo
