import Tidal.Waiting.Stretches
import Tidal.Selection.Lines

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Waiting
noncomputable section
open scoped NNReal

open BianchiIX Real Entropy Deviation
open scoped ENNReal
variable {x : ℝ} {k n a m : ℕ}

theorem avoid (w : GaussWords k) (hk : 0 < k) :
    ∃ d : ℕ+, (d:ℝ) ≤ 2 ∧ ∀ y : ℝ, word y k = w → digits y 0 ≠ d := by
  obtain ⟨a,ha⟩ := exists_digitPrefix w.val w.property.2
  rw [w.property.1] at ha
  have he : word (gaussCode a) k = w := by
    apply Subtype.ext
    rw [word,digits_code]
    exact ha
  have hh (y : ℝ) (hy : word y k = w) : digits y 0 = a 0 := by
    simpa only [digits_code] using same_word.mpr (hy.trans he.symm) 0 hk
  by_cases h : a 0 = 1
  · exact ⟨2,by norm_num,fun y hy => by rw [hh y hy,h]; decide⟩
  exact ⟨1,by norm_num,fun y hy => by rw [hh y hy]; exact h⟩

theorem slow (w : GaussWords k) (hk : 0 < k) :
    ∀ᵐ x ∂phase, ∃ᶠ a : ℕ in atTop, ∀ i : ℕ, 4*(i:ℝ) < log a →
      word (gaussMap^[a+i] x) k ≠ w := by
  obtain ⟨d,hd,hw⟩ := avoid w hk
  filter_upwards [moving id id (run d)] with x hx
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨n,⟨m,hm,he⟩,hn,hN⟩ := (hx.and
    ((eventually_ge_atTop 32).and (eventually_ge_atTop N))).exists
  have hh := date hd hn hm
  refine ⟨n+m*n,hN.trans (Nat.le_add_right ..),?_⟩
  intro i hi hi'
  have hi'' : i < n := by exact_mod_cast (show (i:ℝ) < n by linarith only [hi,hh])
  have hu := same_word.mpr he i hi''
  refine hw _ hi' ?_
  rw [add_comm (n+m*n) i,Function.iterate_add_apply]
  change digits (gaussMap^[n+m*n] x) i = d
  simpa only [digits_code,id_eq] using hu

def LogWait (x : ℝ) :=
  ∀ k : ℕ, 0 < k → ∀ w : GaussWords k,
    (∀ᶠ a : ℕ in atTop, ∃ i : ℕ, (i:ℝ) ≤ 4*log a/mass w ∧
      word (gaussMap^[a+i*k] x) k = w) ∧
    ∃ᶠ a : ℕ in atTop, ∀ i : ℕ, 4*(i:ℝ) < log a → word (gaussMap^[a+i] x) k ≠ w

theorem order : ∀ᵐ x ∂phase, LogWait x := by
  unfold LogWait
  exact ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ae_all_iff.mpr fun w =>
    (moving (fun _ => k) id (fun _ => w)).and (slow w hk)

theorem radial (T : ℝ) :
    ∀ᵐ s ∂volume, Flux.Active (Flux.fill 0 T s) →
      Selection.TypicalTail LogWait (Flux.fill 0 T s) :=
  Selection.transfer order T

end
end Tidal.Waiting
