import Tidal.Ranging.Uniform
import Tidal.Sharp.Interval

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

structure Point (C δ : ℝ) extends Scan C δ where
  window : Window a j t C
  centered : zone (origin a j) (pose a.o t θ)
  positive : 0 ≤ signal (pose a.o t θ)

namespace Point
variable {p : Point C δ} {w : ℕ → Point C δ}

def date (p : Point C δ) := p.a.T p.j
def floor (p : Point C δ) := min p.date (p.a.o.T p.t)
def shape (p : Point C δ) := Shadow.q p.a.r p.j

def originAt (w : ℕ → Point C δ) (i : ℕ) := (w i).a
def number (w : ℕ → Point C δ) (i : ℕ) := (w i).j
def time (w : ℕ → Point C δ) (i : ℕ) := (w i).t
def angle (w : ℕ → Point C δ) (i : ℕ) := (w i).θ

theorem epoch (ht : Tendsto (date ∘ w) atTop atTop) (hs : ScaleAt s (date ∘ w)) :
    Epoch s (originAt w) (number w) C := by
  have he := Instant.fine_epoch (a := originAt w) (j := number w)
    (.of_forall fun i => (w i).good) (ht.mono_left hs.sub)
  exact ⟨he.control,(hs.small.and he.height).mono fun _ hi => hi.1.trans hi.2,hs.reads⟩

theorem reserve (ht : Tendsto (date ∘ w) atTop atTop) (hs : ScaleAt s (date ∘ w)) :
    ∀ᶠ i in s.u, 4*s.height i ≤ (w i).floor := by
  filter_upwards [hs.small,s.top.eventually (eventually_gt_atTop 0),
    (ht.mono_left hs.sub).eventually (Selection.log_dominated 5 (256*C)),
    (tendsto_log_atTop.comp (ht.mono_left hs.sub)).eventually (eventually_ge_atTop 3)]
    with i hi hh hc hl
  change 3 ≤ log (w i).date at hl
  change _ ≤ Flux.Xi (w i).date at hi
  change 256*C*log (w i).date^5 ≤ (w i).date at hc
  rw [Flux.Xi,le_div_iff₀ (by positivity)] at hi
  have hk : 8*s.height i ≤ (w i).date := by
    nlinarith [mul_le_mul_of_nonneg_left (show 8 ≤ log (w i).date^2 by nlinarith) hh.le]
  have hw := (abs_le.mp (w i).window.area).1
  change _ ≤ (w i).a.o.T (w i).t-(w i).date at hw
  apply le_min
  · linarith
  unfold date at *
  linarith only [hc,hk,hw]

end Point

end
end Tidal.Ranging
