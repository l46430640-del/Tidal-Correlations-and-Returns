import Tidal.Universal.All
import Tidal.Universal.Countable

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Universal
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}
open Arrivals

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

variable {Y X Z : ℕ → World} {U I : ℕ → Set ℝ} {F : ℕ → ℝ → ℝ}
  {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}
  {δ M : ℕ → ℝ}

variable {f₀ : ℝ → ℝ} {K : Set ℝ} {ρ : ℝ} {n : ℕ}

/-- A terminal number is tested at the very same normal as the
oscillating branch. Zero requests a full oscillating record. -/
def Sees (s : Model) (W : World) (U : Set ℝ) (ε r x : ℝ) :=
  (r = 0 ∧ Mosaic.Tail W s.g (fun _ => x) ∧ Records.Returns s x) ∨
  (1 ≤ r ∧ x ∈ U ∧ |Island.parameter s.g x - r| < ε)

def region (J S : Set ℝ) (w : ℝ) := {x | if x ∈ J then w = 0 else x ∈ S}
def value (J : Set ℝ) (f : ℝ → ℝ) (w x : ℝ) := if x ∈ J then max 1 w else f x

variable {w : ℝ}

theorem replace (hf : Request S f) (hJ : volume J = 0) (w : ℝ) :
    Request (region J S w) (value J f w) := by
  have hz : ∀ᵐ x ∂volume, x ∉ J := ae_iff.mpr (by simpa using hJ)
  refine ⟨hf.region.congr ?_,hf.values.congr ?_,fun x => ?_⟩
  · filter_upwards [hz] with x hx
    change (x ∈ S) = (x ∈ region J S w)
    simp [region,hx]
  · filter_upwards [hz] with x hx
    simp [value,hx]
  simp only [value]
  split
  · exact le_max_left ..
  exact hf.ordered x

theorem restore (hJ : volume J = 0) (hε : 0 < ε) (hd : d ≤ ε/2)
    (hb : Bounded r L D)
    (h : Step r s W K (region J S w) (value J f w) n L d) :
    Step r s W K S f n L ε := by
  have hh : volume (Ico 0 r.P \ Jᶜ) = 0 := measure_mono_null (fun _ hx => not_not.mp hx.2) hJ
  refine transfer (K := Jᶜ) h le_rfl le_rfl hε hd hb (hh.trans_le bot_le)
    (by rw [hh,zero_mul]; exact bot_le) ?_
  intro x hx
  have hn : x ∉ J := hx
  exact ⟨by simp [region,hn],fun _ => by simpa [value,hn] using half_pos hε⟩

theorem see (h : Standing s W K (region J S w) (value J f w) d x) (hx : x ∈ J)
    (hw : w = 0 ∨ 1 ≤ w) (hd : d ≤ ε) :
    ∀ᶠ y in 𝓝 x, Sees s W K ε w y := by
  rcases hw with rfl|hw
  · exact (h.1 (by simp [region,hx])).mono fun _ hy => .inl ⟨rfl,hy⟩
  have hn : w ≠ 0 := (zero_lt_one.trans_le hw).ne'
  filter_upwards [h.2 (by simp [region,hx,hn])] with y hy
  rw [value,if_pos hx,max_eq_right hw] at hy
  exact .inr ⟨hw,hy.1,hy.2.trans_le hd⟩

end
end Tidal.Universal
