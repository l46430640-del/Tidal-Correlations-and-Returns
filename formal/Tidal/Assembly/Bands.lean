import Tidal.Assembly.Reading
import Tidal.Spelling.Density

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open scoped ENNReal

open Spelling (peak stationary)

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {f : ℕ → ℕ → ℝ} {R w k : ℕ} {c : ℝ}

def errorFloor (N : Assembly δ d C σ u S) (R w : ℕ) (c : ℝ) :=
  sInf {ρ : ℝ | 0 < ρ ∧ c ∈ N.feasible R w ρ}

/-- Every interval between consecutive critical coefficients is
controlled by a single word, independent of the requested lead. -/
def Bands (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ w k : ℕ, 0 < k →
    ∀ c ∈ Ioc (2*((w:ℝ)+k)) (2*((w:ℝ)+k+1)),
      N.errorFloor R w c ∈ Icc (249/500*peak k) (6/5*peak k)

theorem Aligned.bands (h : N.Aligned f) (hu : N.Joint) (hd : N.ExactLoss)
    (hp : 0 < volume S) : N.Bands := by
  intro R hR w k hk c hc
  let A := {ρ : ℝ | 0 < ρ ∧ c ∈ N.feasible R w ρ}
  have hi : 6/5*peak k ∈ A :=
    ⟨mul_pos (by norm_num) (Spelling.peak_pos k),hu.feasible hR hk le_rfl hc.1⟩
  have hb : ∀ r ∈ A, 249/500*peak k ≤ r := by
    intro r hr
    exact le_of_not_gt fun hh =>
      hc.2.not_gt (h.surcharge hd hp hR (s := k) ⟨hr.1,hh⟩ hr.2)
  exact ⟨le_csInf ⟨_,hi⟩ hb,csInf_le ⟨_,hb⟩ hi⟩

/-- Read the error scale at fixed price, without taking the rate
limit in k. Use either single record, counting overlaps. -/
theorem Bands.measured (h : N.Bands) {b : ℕ → Bool} (hb : FromBits b)
    (hR : 1 < R) (hk : 0 < k)
    (hc : c ∈ Ioc (2*((w:ℝ)+k)) (2*((w:ℝ)+k+1))) :
    ∃ F > (0:ℝ), Tendsto (Spelling.sample b k) atTop (𝓝 F) ∧
      N.errorFloor R w c ∈ Icc (2/5*F) (11/10*F) := by
  have he := h R hR w k hk c hc
  have hf := Spelling.density hk
  refine ⟨_,Spelling.stationary_pos k,hb.1.1 k,?_⟩
  constructor <;> linarith only [he.1,he.2,hf.1,hf.2,Spelling.peak_pos k]

end
end Tidal.Letter.Assembly
