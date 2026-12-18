import Tidal.Advance.Comparison
import Tidal.Watch.Deadline

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data
open Instant Particle Tides Spectral Residue

open Watch

variable {A C x : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {M r : ℕ → ℝ}

namespace Logbook
variable (b)

/-- The two horizons are compared on the recorded era lengths.
The first digit has index zero; the first bit tests the first iterate. -/
def Horizons (a : ℕ) (r ε : ℝ) :=
  let B := common Watch.future r ε
  let D := common digit r ε
  let J := Nat.findGreatest (fun i => i < D ∧ b.length (a+i) ≠ 2) D
  gaussMap^[a] x ∈ input r ε ∧ (D ∈ disputed digit r ε ∧ B ∈ disputed Watch.future r ε) ∧
    B ≤ D ∧ 2^(D-B-1) ≤ a+B+3 ∧
    (∀ i, B < i → i < D → b.length (a+i) = 2) ∧
    (B = D ∨ B = J ∨ (B = J+1 ∧ IsLeast (gaussMap^[B] '' input r ε) median))

theorem horizons (hx : Watch.Typical x) :
    ∀ᶠ a : ℕ in atTop, ∀ r ε, 0 < ε → gaussMap^[a] x ∈ input r ε → b.Horizons a r ε := by
  filter_upwards [hx.deficit] with a ha r ε hε hz
  have eq (i : ℕ) : b.length (a+i) = digit (gaussMap^[a] x) i := by
    rw [b.digits,digit,digit,add_comm a,Function.iterate_add_apply]
  refine ⟨hz,Watch.finite hz hε,shorter r ε,ha r ε hz,fun i hi hd => (eq i).trans (twos hz hi hd),?_⟩
  simpa only [Watch.last,eq] using deadlines hz

/-- Both maximal prefixes, the finite comparison and the common rate
per nat of precision. -/
structure Ahead (r M : ℕ → ℝ) : Prop where
  forecasts : b.Predicts r M
  bits : Tendsto (fun i => common Watch.future (r i) (exp (-M i))/M i) atTop (𝓝 (1/h))
  lengths : Tendsto (fun i => common digit (r i) (exp (-M i))/M i) atTop (𝓝 (1/h))
  compare : ∀ᶠ i in atTop, b.Horizons i (r i) (exp (-M i))

def Input (i : ℕ) (ε z : ℝ) :=
  b.Reported i ε z ∨ |z - b.phaseAt (b.w.hit (b.j i))| ≤ ε ∨
    |z - b.phaseAt (b.w.bit i)| ≤ ε

theorem of_accurate (hx : Watch.Typical x) (hm : Watch.Precision M)
    (he : Watch.Accurate x M r) : b.Ahead r M := by
  refine ⟨b.both hx hm he,hx.prediction hm bit_read he,hx.prediction hm digit_read he,?_⟩
  filter_upwards [he,b.horizons hx] with i hi h'
  exact h' _ _ (exp_pos _) ⟨hx.base.typical.1.iter i,hi.trans (by linarith only [exp_pos (-M i)])⟩

theorem ahead (hx : Watch.Typical x) (hm : Watch.Precision M) (h : b.Within M)
    (hr : ∀ᶠ i in atTop, b.Input i (exp (-M i)) (r i)) :
    b.Ahead r M := by
  have he : Watch.Accurate x M r := by
    have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm.top)
    filter_upwards [b.sharp_early h,b.sharp_late h,hr,ht.eventually_le_const
      (by norm_num : (0:ℝ)<1/10)] with i hp hq hi hu
    have hd := exp_pos (-M i)
    rcases hi with hi|hi|hi
    · exact (b.corrected hd.le hu hp.1 hq.1 hi).trans
        (mul_le_of_le_one_right (by positivity) (b.chain.point.iter i).1.2.le)
    · exact (abs_sub_le _ _ _).trans ((add_le_add hi hp.2).trans (by linarith))
    exact (abs_sub_le _ _ _).trans ((add_le_add hi hq.2).trans (by linarith))
  exact b.of_accurate hx hm he

end Logbook

theorem Actual.matrix_ahead (p : Actual g b) (f : Axes b)
    (hx : Watch.Typical x) (hm : Watch.Precision M) (h : b.Within M)
    (hr : ∀ᶠ i in atTop, f.Meter g i (exp (-M i)) (r i)) :
    b.Ahead r M :=
  b.ahead hx hm h ((p.metered f hm hr).mono fun _ hi => Or.inl hi)

end
end Tidal.Letter
