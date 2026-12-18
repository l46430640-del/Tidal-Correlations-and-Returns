import Tidal.Section.Phase

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

/-! Evaluate the integration constant in the almost isometric
coordinate. At fixed momentum, only the expansion is needed. -/

variable {x : State} {u : Base} {σ l c C : ℝ}

def root (σ : ℝ) (x : State) := State.h x + σ*gap x

theorem root_close (hs : σ = 1 ∨ σ = -1) (hl : l ∈ sheet c C σ u) :
    let y := Selection.datum u l
    |root σ y-2*n y| ≤ 2*exp (-Xi (u 0))*State.h y := by
  let y := Selection.datum u l
  have hg := (abs_nonneg _).trans_lt (gap_strict (x := y) rfl)
  have hh : gap y ≤ State.h y := le_of_sq_le_sq
    (by linarith only [(gap_sq (x := y) rfl).1,sq_nonneg (speed y)]) (hpos _).le
  have he : root σ y-2*n y = (slope u l+σ)*gap y := by
    rw [add_mul,slope]
    change _ = _/gap y * gap y + _
    rw [div_mul_cancel₀ _ hg.ne']
    change State.h y+σ*gap y-2*n y = State.h y-2*n y+σ*gap y
    ring
  dsimp only
  rw [he,abs_mul,abs_of_pos hg]
  exact mul_le_mul (slope_near hs hl) hh hg.le (by positivity)

theorem moment (hv : 0 < speed x) (hz : x 1 = 0) (hs : σ = 1 ∨ σ = -1) :
    0 < root σ x ∧ log (root σ x) = log (speed x)-σ*log (reading x) := by
  have hp := (reading_eq hz hv).1.1
  have he : reading x * (State.h x+gap x) = speed x :=
    div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg (hpos _) (sqrt_nonneg _)).ne'
  rcases hs with rfl|rfl
  · have eq : root 1 x = speed x/reading x := by
      rw [root,one_mul,eq_div_iff hp.ne',mul_comm,he]
    rw [eq,log_div hv.ne' hp.ne',one_mul]
    exact ⟨by positivity,rfl⟩
  · have eq : root (-1) x = speed x * reading x := by
      apply mul_right_cancel₀ (add_pos_of_pos_of_nonneg (hpos x) (show 0 ≤ gap x from sqrt_nonneg _)).ne'
      rw [mul_assoc (speed x),he,root]
      linarith only [(gap_sq hz).1]
    rw [eq,log_mul hv.ne' hp.ne',neg_one_mul,sub_neg_eq_add]
    exact ⟨by positivity,rfl⟩

theorem expansion (hv : 0 < speed x) (hz : x 1 = 0) (hs : σ = 1 ∨ σ = -1) :
    |log (reading x)+σ*(log (2*n x/speed x))| = |log (root σ x/(2*n x))| := by
  have hn : 0 < 2*n x := mul_pos two_pos (exp_pos _)
  rw [log_div (moment hv hz hs).1.ne' hn.ne',log_div hn.ne' hv.ne',(moment hv hz hs).2]
  rcases hs with rfl|rfl
  · rw [← abs_neg (log (reading x)+_)]
    congr 1
    ring
  · congr 1; ring

end
end Tidal.Section
