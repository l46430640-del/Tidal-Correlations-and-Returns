import Tidal.Location.Rational
import Tidal.Finite.Levels
import Tidal.Spectrum.Gaps

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

/-- Restart the estimates, keeping the physical crossings and the exact
phase determined by their infinite future. -/
def suffix (a : Train) (j : ℕ) : Train :=
  ⟨a.o,fun i => a.z (j+i),fun i => a.chain (j+i)⟩

theorem suffix_good {a : Train} {C : ℝ} (g : a.Good C) (j : ℕ) : (suffix a j).Good C :=
  ⟨fun i => g.energy (j+i),fun i => g.speed (j+i),fun i => g.gap (j+i),
    fun t ht => g.lapse t (((zeroes a).monotone (Nat.zero_le j)).trans ht)⟩

theorem suffix_phase (a : Train) (j i : ℕ) :
    Shadow.phase (suffix a j).r i = Shadow.phase a.r (j+i) := by
  have h (k : ℕ) : back (suffix a j).r i k 0 = back a.r (j+i) k 0 := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp only [back,ih]; rfl
  exact tendsto_nhds_unique (Shadow.limit _ _) ((Shadow.limit a.r (j+i)).congr fun k => (h k).symm)

theorem phase_accuracy {b : ℝ} (hb : 1 ≤ b) (ht : b < 2) (C : ℝ) :
    ∃ A : ℝ, ∀ (a : Train) (j : ℕ), a.Good C → A ≤ a.T j →
      |Shadow.phase a.r j - a.r j| ≤ exp (-(b*a.T j)) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Train.large_enough hb ht C)
  refine ⟨A,fun a j g hj => ?_⟩
  have late : (suffix a j).Late C b := ⟨suffix_good g j,hb,hA _ hj⟩
  have h := late.shadow 0
  rw [suffix_phase] at h
  exact h

variable {C b : ℝ} {a : Train}

/-- The accumulated logarithmic error fits in a single decreasing budget. -/
theorem gain_cost (h : a.Late C b) (j : ℕ) :
    |log (a.H (j+1)) - log (a.H j) - log (gain (Shadow.phase a.r j))| ≤
      18*a.B b j - 18*a.B b (j+1) := by
  apply (energy_step (a.vpos j) (a.vlt j) (a.vlt (j+1)) (h.bound j) (closed a.r j)).2.trans
  have hs : |Shadow.phase a.r j - phaseR (a.H j) (a.v j)| ≤ a.B b j := h.shadow j
  linarith only [hs,(h.weights j).2,h.half j]

theorem log_inverse {x y r : ℝ} (hy : 0 ≤ y) (hx : x = Shadow.inv r y) :
    log (gain x) = Shadow.scale y - Shadow.scale x - 2*log (1+y) := by
  have he : gain x = (1+y^2)/(1+x^2)/(1+y)^2 := by
    rw [hx,Shadow.inv]
    split <;> unfold gain <;> field_simp <;> ring
  rw [he,log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_pow]
  norm_num [Shadow.scale]

theorem energy_clock (h : a.Late C b) (j : ℕ) :
    |Shadow.base a.H a.r (j+1) - Shadow.base a.H a.r j + 2*log (1+Shadow.phase a.r (j+1))| ≤
      18*a.B b j - 18*a.B b (j+1) := by
  have h₁ := gain_cost h j
  rw [log_inverse (closed _ _).1 (recurrence a.r j)] at h₁
  unfold Shadow.base
  convert h₁ using 2
  ring

theorem phase_lower (h : Controlled a C) (j : ℕ) :
    1 ≤ 128*C*log (a.T j)^3 * Shadow.phase a.r j := by
  obtain ⟨ht,hc,_,_,he⟩ := h.late.sizes j
  have hp : 0 < a.T j := by linarith
  have hl := log_pos (show 1 < a.T j by linarith)
  have hu : 2*a.H j*a.r j = a.v j*(1+a.r j^2) := (phase_eq (a.vpos j) (a.vlt j)).2.2
  have hv : a.v j ≤ 2*a.H j*a.r j := by
    linarith only [hu,mul_nonneg (a.vpos j).le (sq_nonneg (a.r j))]
  have hh := h.late.energy j
  have hd : a.H j ≤ 1/3 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hh,hc]
  have hb : |Shadow.phase a.r j - a.r j| ≤ a.v j/2 := by
    apply (h.late.shadow j).trans
    rw [exp_neg,inv_eq_one_div]
    apply (one_div_lt_one_div_of_lt (by positivity) he).le.trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [h.late.speed j]
  have hr : a.r j ≤ 2*Shadow.phase a.r j := by
    linarith only [hv, (abs_le.mp hb).1, (a.observed j).1,
      mul_le_mul_of_nonneg_right hd (a.observed j).1.le]
  have hq := ((h.tail.rough _ (a.starts j)).crossing (a.chain j).left).velocity
  rw [Flux.chart_h (a.starts j)] at hq
  change a.H j ≤ 32*C*log (a.T j)^3*a.v j at hq
  have he' : 0 < C := by linarith only [hh,mul_pos hp ((a.vpos j).trans (a.vlt j))]
  apply le_of_mul_le_mul_left _ ((a.vpos j).trans (a.vlt j))
  have hv' : a.v j ≤ 4*a.H j*Shadow.phase a.r j := by
    linarith only [hv,mul_le_mul_of_nonneg_left hr ((a.vpos j).trans (a.vlt j)).le]
  linarith only [hq,mul_le_mul_of_nonneg_left hv' (show 0 ≤ C*log (a.T j)^3 by positivity)]

theorem era_accuracy (hb : 1 ≤ b) (ht : b < 2) (C : ℝ) :
    ∃ A : ℝ, ∀ (a : Train) (j : ℕ) (_g : a.Good C) (d : Regular a.r), A ≤ a.T j →
      |Shadow.base a.H a.r (d.next j) - Shadow.base a.H a.r j - 2*log (Shadow.phase a.r j)| ≤
        18*exp (-(b*a.T j)) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Train.large_enough hb ht C)
  refine ⟨A,fun a j g d hj => ?_⟩
  have late : (suffix a j).Late C b := ⟨suffix_good g j,hb,hA _ hj⟩
  have h := late.regular.era_clock (B := fun k => 18*(suffix a j).B b k) (gain_cost late) 0
  have hn : j+late.regular.next 0 = d.next j := by
    have he := late.regular.floor 0
    rw [Shadow.q,suffix_phase,Nat.add_zero,← show Shadow.q a.r j = 1 / Shadow.phase a.r j from rfl,d.floor] at he
    unfold Regular.next
    omega
  unfold Shadow.base at h ⊢
  simp only [suffix_phase,show ∀ k, (suffix a j).H k = a.H (j+k) from fun _ => rfl,
    hn,Nat.add_zero] at h
  exact h.trans (sub_le_self _ (mul_nonneg (by norm_num) (Train.Bpos ..).le))

end
end Tidal.Sharp
