import Tidal.Percentile.Position
import Tidal.Scan.Printed

open Set Filter Topology Real
namespace Tidal.Percentile
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory Letter
open scoped Classical ENNReal

open Letter.Scan

def sample (σ : ℝ → ℂ) (c : Cut) (i : ℕ) := σ (Scan.time σ c i)

def height (σ : ℝ → ℂ) (c : Cut) (i : ℕ) := |(sample σ c i).re|

def score (σ : ℝ → ℂ) (f : ℕ → Cut) (i : ℕ) :=
  Ranks.rank (Spectral.recover (sample σ (f i) i) - 1)

def scale (c : Cut) (x : ℝ) := match c with
  | .early => -Spectral.negative (1+x)
  | .late => Ranks.height x

theorem rising : StrictMonoOn Spectral.negative (Ioi 1) := by
  intro x hx y hy h
  change 1 < x at hx
  change 1 < y at hy
  exact Pulse.early_mono (R := ℝ) (one_lt_pow₀ hx (by decide : 2 ≠ 0))
    (one_lt_pow₀ hy (by decide : 2 ≠ 0)) (by nlinarith)

theorem falling (c : Cut) : StrictAntiOn (scale c) (Ioo 0 1) := by
  intro x hx y hy h
  cases c
  · exact neg_lt_neg (rising (show 1 < 1+x by linarith [hx.1])
      (show 1 < 1+y by linarith [hy.1]) (by linarith))
  exact Ranks.decrease hx.1 h hy.2.le

theorem log_rising : StrictMonoOn Ranks.rank (Ioo 0 1) := by
  intro x hx y _ h
  exact div_lt_div_of_pos_right (log_lt_log (by linarith [hx.1]) (by linarith)) log_two_pos

variable {A C x : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {f : Axes b}

theorem scale_eq (z : Readings g f) (c : Cut) (i : ℕ) :
    let u := Spectral.recover (sample (f.signal g) c i) - 1
    u ∈ Ioo (0:ℝ) 1 ∧ scale c u = height (f.signal g) c i := by
  have he := ((z.marked (b.on_clock (b.stamp_in c i)) c).mpr ⟨i,rfl⟩).2
  let t := f.signal g (b.stamp c i)
  dsimp only [height,sample]
  rw [z.stamps]
  cases c
  case late =>
    change 1 < t.re at he
    rw [Spectral.recover,if_neg (show ¬ t.re < 0 by linarith),add_sub_cancel_left,
      abs_of_pos (zero_lt_one.trans he)]
    exact Ranks.decoded he
  change t.re < -4 at he
  have hn : t.re < 0 := by linarith
  obtain ⟨q,⟨hq,hv⟩,_⟩ := Spectral.negative_range hn
  have hr : Spectral.recover t = q := by rw [Spectral.recover,if_pos hn,← hv,Spectral.recovered hq]
  have hu : q < 2 := (rising.lt_iff_lt hq (by norm_num : (1:ℝ) < 2)).mp (by
    rw [hv,show Spectral.negative 2 = -4 by norm_num [Spectral.negative,Cuts.passage]]
    exact he)
  rw [hr,abs_of_neg hn,scale,add_sub_cancel]
  exact ⟨⟨by linarith,by linarith⟩,congrArg Neg.neg hv⟩

theorem score_unit (z : Readings g f) (c : ℕ → Cut) (i : ℕ) :
    score (f.signal g) c i ∈ Icc (0:ℝ) 1 :=
  Ioo_subset_Icc_self <| Ranks.rank_range (scale_eq z (c i) i).1

theorem order (z : Readings g f) (c : Cut) :
    Orders (score (f.signal g) (fun _ => c)) (height (f.signal g) c) := by
  intro i j
  obtain ⟨hi,he⟩ := scale_eq z c i
  obtain ⟨hj,hq⟩ := scale_eq z c j
  rw [score,score,log_rising.le_iff_le hj hi,← he,← hq]
  exact ((falling c).le_iff_ge hi hj).symm

end
end Tidal.Percentile
