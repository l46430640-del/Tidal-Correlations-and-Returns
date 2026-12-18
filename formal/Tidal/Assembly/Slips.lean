import Tidal.Assembly.Pairing
import Tidal.Streak.Slip

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- One step produces the alternating interval for every pair of
launches. The same records show the usual disagreement at every lag. -/
def Slips (N : Assembly δ d C σ u S) :=
  ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ∀ D, RightFull D → ∀ B : ℝ, ∀ v > 0, ∃ᶠ i in atTop,
      ∃ ε ∈ D, ε ∈ N.changes a ∧ ε ∈ Ioo 0 v ∧
        ∀ c x y (f : Axes (N.west a x)) (t : Axes (N.series a y ε)) j k,
        let g := ((N.model c a).world ε).g
        let X := f.signal g
        let Y := t.signal g
        let U := Scan.word X j
        let V := Scan.word Y k
        Streak.Slip U V (Scan.lengths X j) (Scan.lengths Y k) i
          (Streak.duration (Streak.level 1 ε+B)) ∧
        ∀ b e, Tendsto (Scan.fraction (fun r => U (r+b)) (fun r => V (r+e))) atTop (𝓝 (1/2)) ∧
          ∃ᶠ r in atTop, U (r+b) ≠ V (r+e)

theorem Aligned.slips (h : N.Aligned w) (hm : MeasurableSet S)
    (hs : S ⊆ Selection.selected C σ u) (hf : Selection.Family C σ u) :
    N.Slips := by
  filter_upwards [Streak.full_fibre hf hs hm] with l hl
  obtain ⟨E,he,hl,hu,hx⟩ := hl
  let a : S := ⟨l,he hl⟩
  refine ⟨he hl,fun D hD B v hv => ?_⟩
  apply ((Streak.law hu hl hx).slip (Streak.full_inter hD (h.full a).2.2) B hv).mono
  rintro i ⟨ε,⟨hε,he'⟩,hi,_,hz⟩
  refine ⟨ε,hε,he',hi,fun c x y f t j k => ?_⟩
  let z := h.pairing c a x y
  have hb := z.here_all ε f
  have hr := z.there_all ε (.inr he') t
  dsimp only
  rw [hb.bits,hr.bits,hb.digits,hr.digits]
  refine ⟨?_,Streak.shifted (z.statistics.changes ε he')⟩
  rw [Logbook.word_eq,Logbook.word_eq,Logbook.digits,Logbook.digits]
  simp only [phases,step,if_pos he']
  exact hz

end Tidal.Letter.Assembly
