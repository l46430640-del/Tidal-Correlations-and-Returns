import Tidal.Alert.Report
import Tidal.Bell.Prices
import Tidal.Alert.Ruler
import Tidal.Grid.Cylinder

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter Echo

variable {δ d C σ l t : ℝ} {u : Flux.Base} {D : Set ℝ}

def Before (x y Z : ℝ) :=
  ∀ a : ℕ, (a:ℝ) < Z →
    (∀ s ≤ a, Alert.row x s = Alert.row y s) ∧
    |gaussMap^[a] x-gaussMap^[a] y| ≤ (1/2:ℝ)^a

/-- Before calibration, even after advancing to the current round
there are at least as many common digits ahead as behind. -/
theorem prefix_data (p : Family δ d C σ l t u D) :
    ∀ᶠ ε in 𝓝[D] 0, let x := Selection.record u l
      let y := phases u l D ε
      Point x ∧ Point y ∧ Agree (splitAt x y) x y ∧
        ∀ a : ℕ, (a:ℝ) < 2*log (m ε) → a+a ≤ splitAt x y := by
  obtain ⟨_,_,hn⟩ := Alert.joint p
  obtain ⟨_,_,hr⟩ := Alert.ruler p one_pos 0
  have hv := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn.late).const_mul 4
  filter_upwards [hn.sites,hr,hn.late.eventually (eventually_gt_atTop 0),
    hv.eventually_lt hn.extent (by simpa using one_div_pos.mpr hpos)]
    with ε hs hz hp he
  intro x y
  refine ⟨hn.regular.point _ hs.1,hn.regular.point _ hs.2,hz.agree,?_⟩
  intro a ha
  change 4*(log (m ε)/m ε) < (splitAt x y:ℝ)/m ε at he
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hp] at he
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add]
  linarith only [ha,he]

theorem before (p : Family δ d C σ l t u D) :
    ∀ᶠ ε in 𝓝[D] 0, Before (Selection.record u l) (phases u l D ε) (2*log (m ε)) := by
  obtain ⟨_,_,hw⟩ := Alert.full_window p one_pos 0
  filter_upwards [prefix_data p,hw,(timing p 0).2] with ε hs hz ht a ha
  let x := Selection.record u l
  let y := phases u l D ε
  change 2*log (m ε) ≤ ((min (gap x y) (splitAt x y)-0:ℕ):ℝ) at ht
  rw [Nat.sub_zero] at ht
  have hi := Nat.cast_lt.mp (ha.trans_le ht)
  have hw' := hz _ ht (min_le_right ..)
  refine ⟨fun s hs => Alert.matching hw'.bits hw'.digits le_rfl s (hs.trans_lt hi),?_⟩
  exact (Watch.diameter (hs.1.iter a) (hs.2.1.iter a)
    (hs.2.2.1.shift (hs.2.2.2 a ha))).trans (Grid.decay ..)

end
end Tidal.Bell
