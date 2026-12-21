import Tidal.Passage.Converge

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

def readingAt (a : Train) (θ : ℝ) (i : ℕ) :=
  Optics.balance (observation a.o (Zoom.pivot a i θ) θ)

theorem magnetic_formula {q : ℝ} (hq : 1 ≤ q) : magnetic q = mag (skew q) := by
  have hp := zero_lt_one.trans_le hq
  unfold magnetic mag skew; field_simp; ring

theorem mag_order {p q : ℝ} (hp : 1 ≤ p) (hq : p ≤ q) : magnetic p ≤ magnetic q := by
  rw [magnetic_formula hp,magnetic_formula (hp.trans hq)]
  unfold mag
  linarith only [pow_le_pow_left₀ (skew_pos hp).le (order hp hq) 2]

theorem read_gap (a : Train) (ha : sin θ ≠ 0) :
    Tendsto (readingAt a θ) atTop (𝓝 (4/3)) ∨
      ∃ R ≤ 7/6, ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
        Tendsto (readingAt a θ ∘ j) atTop (𝓝 R) := by
  rcases split a with h|⟨q,⟨hq,hq'⟩,j,hj,h⟩
  · left
    have he : magnetic phi = 4/3 := by
      rw [magnetic_formula high_phi.le,skew_phi,mag,div_pow,sq_sqrt (by norm_num)]
      norm_num
    rw [← he]
    exact balance_limit (j := id) tendsto_id high_phi.le h (peaks a ha)
  refine .inr ⟨magnetic q,?_,j,hj,balance_limit hj hq h (hj.eventually (peaks a ha))⟩
  refine (mag_order hq hq').trans_eq ?_
  rw [magnetic,div_pow,sq_sqrt (by norm_num)]
  norm_num

theorem bound {q : ℝ} (hq : q ∈ Icc 1 phi) :
    6/(5*√5) ≤ 3/(4*skew q^3) := by
  have hp := skew_pos hq.1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := (order hq.1 hq.2).trans_eq skew_phi
  have hu := pow_le_pow_left₀ hp.le hh 3
  rw [div_pow,pow_succ (√5),sq_sqrt (by norm_num)] at hu
  linarith

theorem unbounded {ι : Type} {l : Filter ι} {f : ι → ℝ} (ht : Tendsto f l atTop)
    (hb : 0 < b) (hs : Tendsto (fun m => normalized o (f m) θ) l (𝓝 b)) :
    Tendsto (fun m => invariant o (f m) θ) l atTop := by
  have hi := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
    ((inflation o (fun _ => θ)).comp ht)
  refine (hs.pos_mul_atTop hb hi).congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop o.a)] with m hm
  have hh := o.hpos hm
  have hl := lapse_pos hm θ
  simp only [normalized,reserve,Function.comp_apply]
  field_simp

end
end Tidal.Passage
