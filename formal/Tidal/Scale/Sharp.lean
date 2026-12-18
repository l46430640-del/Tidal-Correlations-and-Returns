import Tidal.Scale.Frequency
import Tidal.Scale.Late
import Tidal.Scale.Omission

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

open Letter.Span (frequencyAtLeast)

variable {A σ l δ M : ℝ} {E H : Set ℝ} {f : ℝ → ℝ}
  {u : ℕ → Bool} {r : ℕ → ℕ} {V : ℝ → ℕ → Bool} {T : ℝ → ℕ → ℕ}

def Strikes (H : Set ℝ) (r : ℕ → ℕ) (T : ℝ → ℕ → ℕ) (δ : ℝ) (j n : ℕ) :=
  ∃ ε ∈ H, ε ∈ Ioo 0 δ ∧ Ring r (T ε) ε n j

structure Sharp (H : Set ℝ) (u : ℕ → Bool) (r : ℕ → ℕ)
    (V : ℝ → ℕ → Bool) (T : ℝ → ℕ → ℕ) (δ : ℝ) : Prop where
  early : frequencyAtLeast (Strikes H r T δ 1) (share [8] (by simp [Echo.Legal]))
  late : frequencyAtLeast (Strikes H r T δ 5) (share [1,1,1,1,100] (by simp [Echo.Legal]))
  inverse : ∀ (M : ℝ), 0 < M → ∀ (b : ℕ) (_hb : 3 < b), 3200*M < b →
    frequencyAtLeast (Ambiguous H u r V T δ M)
      (share [4,b,4] (by simp [Echo.Legal,show 1 ≤ b from le_trans (by decide) _hb.le]))

theorem sharp {C : ℝ} {p : Letter.Logbook A C (f l)}
    (h : Supply A σ l E H f) (ht : error A ≤ 1/32) (hb : Letter.Marginal p)
    (hx : Base (f l)) (hy : ∀ ε ∈ H, Base (f (l+ε))) (hδ : 0 < δ)
    (hu : u = bits (f l)) (hr : r = digit (f l))
    (hv : ∀ ε ∈ H, V ε = bits (f (l+ε))) (hw : ∀ ε ∈ H, T ε = digit (f (l+ε))) :
    Sharp H u r V T δ := by
  subst r u
  constructor
  · refine signed h.point hb h.chart.1 (.inl rfl) _ ⟨0,rfl⟩ ?_
    filter_upwards [h.available hδ (P := {[1]}) (by simp [Echo.Legal])] with n hn hs he
    obtain ⟨ε,hε,hp,hi⟩ := quick h hs he hn
    exact ⟨ε,hε,hp,by rw [hw ε hε]; exact hi⟩
  · refine signed h.point hb h.chart.1 (.inr rfl) _ ⟨2,rfl⟩ ?_
    filter_upwards [h.available hδ (P := {[2,100]}) (by simp [Echo.Legal])] with n hn hs he
    obtain ⟨ε,hε,hp,hi⟩ := slow h ht hs he hn
    exact ⟨ε,hε,hp,by rw [hw ε hε]; exact hi⟩
  intro M hM b hB hb'
  refine signed h.point hb h.chart.1 (.inl rfl) _ ⟨1,rfl⟩ ?_
  have hp : ∀ p ∈ ({[3,1,b],[3,1,3]} : Finset (List ℕ)), Echo.Legal p := by
    simp [Echo.Legal]; omega
  filter_upwards [h.available hδ hp] with n hn hs he
  obtain ⟨ε,hε,hp,η,hη,hq,hg,hb⟩ := ambiguous h hx hy hB hM hb' hs he hn
  refine ⟨ε,hε,hp,η,hη,hq,hg,?_⟩
  rw [hv _ hε,hv _ hη,hw _ hε,hw _ hη]
  exact hb

end
end Tidal.Scale
