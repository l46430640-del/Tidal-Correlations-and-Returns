import Tidal.Assembly.Defer
import Tidal.Assembly.Causal

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover Bell
open scoped Classical

variable {A C d x y ε : ℝ} {R J w : ℕ} {p : ℕ → ℝ}
  {X Y : ℝ → ℂ} {i j : ℕ → Scan.Cut} {q : ℕ × ℕ}

def restart (ε : ℝ) := ⌈4*log (m ε)⌉₊

/-- Wait until the observed lengths determine every uncalibrated
display after the given initial strings. Then play the entire prefix,
including any answer given before calibration. -/
def rewind (A C d : ℝ) (Z : ℝ → ℝ) (P : Recorder R p) (s t : Starts R p J) :
    Strategy := fun ε a e F H =>
  if restart ε ≤ a then
    if h : e = Grid.places R (Z ε) then
      played a (rerun P ε a (recover A C d ε (Z ε) (h ▸ F) s)
        (recover A C d ε (Z ε) (h ▸ H) t))
    else none
  else none

theorem rewind_timely (P : Recorder R p) (Z : ℝ → ℝ)
    (hx : Locked R p A C d x J) (hR : 1 < R)
    (hp : Point x) (hq : Point y) (ha : Agree q.2 x y)
    (hf : Tracked A C d x X i) (hg : Tracked A C d y Y j)
    (hr : restart ε ≤ min q.1 q.2-w)
    (hb : ∀ a : ℕ, 2*log (m ε) ≤ a → a ≤ min q.1 q.2-w → p a ≤ Z ε)
    (ht : Online.Timely (observe P ε X Y i j) w q) :
    Online.Timely (Online.run (rewind A C d Z P (hf.start R p J) (hg.start R p J))
      R ε (Z ε) X Y i j) w q := by
  apply defer (F := fun a => rerun P ε a (archive R p a X i) (archive R p a Y j)) ht hr
  · exact fun _ hi => if_neg (not_le.mpr hi)
  intro a he hl
  have hv : Available p a ε (Z ε) := by
    refine ⟨fun b hb => ?_,fun b h₁ h₂ => hb b h₂ (h₁.trans hl)⟩
    have hc := (Nat.ceil_le.mp he : 4*log (m ε) ≤ a)
    exact Nat.cast_le (α := ℝ) |>.mp (by rw [Nat.cast_add]; linarith only [hb,hc])
  refine ⟨?_,fun _ h => rerun_eq P h⟩
  rw [Online.run,rewind,if_pos he,dif_pos rfl]
  rw [hx.recover hR hv hp hp (fun _ _ => rfl) hf, hx.recover hR hv hp hq
    (fun b h => ha b (h.trans_le (hl.trans ((Nat.sub_le ..).trans (min_le_right ..))))) hg]

theorem restart_le {δ σ l z : ℝ} {u : Flux.Base} {D : Set ℝ}
    (f : Family δ d C σ l z u D) (w : ℕ) :
    ∀ᶠ ε in 𝓝[D] 0, restart ε ≤ roundAt u l D w ε := by
  have hm := m_top.mono_left (nhdsWithin_mono 0 f.selection.law.positive)
  have hu := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm).const_mul 4).add
    (hm.const_div_atTop 4)
  filter_upwards [hu.eventually_lt (timing f w).1 (by simpa using one_div_pos.mpr hpos),
    hm.eventually (eventually_gt_atTop 0)] with ε he hp
  simp only [Function.comp_apply,id_eq,← mul_div_assoc,← add_div,div_lt_div_iff_of_pos_right hp,
    Resolution.count,Nat.cast_add,Nat.cast_ofNat] at he
  exact Nat.ceil_le.mpr (by linarith only [he])

end
end Tidal.Letter.Assembly
