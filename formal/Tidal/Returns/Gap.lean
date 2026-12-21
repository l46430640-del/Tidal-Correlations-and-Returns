import Tidal.Returns.Sequence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Paths
variable {γ : Route} {R : ℝ → ℝ} {J D : Set ℝ}

open Passage Shadow
variable {w : Train} {i : ℕ} {d q δ j k : ℝ} {ψ : ℝ → ℝ}

open Tidal.Frame Panorama
variable {v m : ℝ}

open Zoom (Side)
variable {l : ℕ → ℕ} {σ : Side}

def Golden (s : Model) (r : Reference) (w : Train) :=
  Along s r w id phi ∧ (∀ σ, Approaches s r w id σ (1/4)) ∧
    Passage.magnetic phi = 4/3 ∧ 3/(4*skew phi^3) = 6/(5*√5)

def Separated (s : Model) (r : Reference) (w : Train) :=
  ∃ q ∈ Icc 1 (√2), ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧ Along s r w l q ∧
    (76+12*√2)/343 ≤ kasnerStrength .incoming q ∧
    kasnerStrength .outgoing q ≤ (76-12*√2)/343 ∧
    24*√2/343 ≤ kasnerStrength .incoming q - kasnerStrength .outgoing q ∧
    Passage.magnetic q ≤ 7/6 ∧ 4*√2/9 ≤ 3/(4*skew q^3)

theorem separation (hq : q ∈ Icc 1 (√2)) :
    Passage.magnetic q ≤ 7/6 ∧ 4*√2/9 ≤ 3/(4*skew q^3) := by
  have he := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs := skew_pos hq.1
  have hh : skew (√2) = 3*√2/4 := by
    have hp := zero_lt_one.trans_le (hq.1.trans hq.2)
    rw [skew,show 1/√2 = √2/2 by rw [div_eq_div_iff hp.ne' two_ne_zero]; linarith only [he]]
    ring
  constructor
  · refine (mag_order hq.1 hq.2).trans_eq ?_
    rw [Passage.magnetic,div_pow,he]
    norm_num
  have hl := pow_le_pow_left₀ hs.le ((Passage.order hq.1 hq.2).trans_eq hh) 3
  refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3)
    (mul_pos (by norm_num : (0:ℝ)<4) (pow_pos hs 3)) (mul_le_mul_of_nonneg_left hl (by norm_num)))
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have hh' : (√2)^4 = 4 := by rw [show 4 = 2*2 from rfl,pow_mul,he]; norm_num
  linarith only [hh']

theorem gap (h : Represents r s.g) (hw : w.o = r.o) :
    Golden s r w ∨ Separated s r w := by
  rcases alternative h hw with hg|⟨q,hq,l,hl,he⟩
  · refine .inl ⟨hg,fun σ => golden_level σ ▸ hg.1 σ,?_,?_⟩
    · rw [magnetic_formula high_phi.le,skew_phi,mag,div_pow,sq_sqrt (by norm_num)]
      norm_num
    rw [skew_phi,div_pow,pow_succ (√5),sq_sqrt (by norm_num)]
    ring
  obtain ⟨ha,hb⟩ := thresholds hq
  exact .inr ⟨q,hq,l,hl,he,ha,hb,by linarith only [ha,hb],separation hq⟩

end
end Tidal.Returns
