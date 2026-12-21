import Tidal.Science.Display
import Tidal.Calibration.Sensitivity

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Residue Watch Pencil Calibration

variable {A C A' C' x y : ℝ}

namespace Logbook
variable (b : Logbook A C x)

/-- P at the last negative crossing before a bit, E at that bit.
Both are positive magnitudes; each is a raw reading. -/
def P (i : ℕ) := -number b.a b.θ (b.w.hit (b.j i))
def E (i : ℕ) := number b.a b.θ (b.w.bit i)

theorem P_pos (i : ℕ) : 0 < b.P i :=
  neg_pos.mpr (b.record.hit _ (b.paired_event i).1).2.2

theorem E_gt (i : ℕ) : 1 < b.E i := (b.record.bit i).2.2

theorem E_eq (i : ℕ) : inferred (b.E i) = ((2:ℝ)^b.rank i)^2 := by
  have hh : (2:ℝ)^b.rank i = 1+b.reading i := sub_eq_iff_eq_add'.mp (estimate_rank b.record i)
  rw [hh]
  rfl

private theorem fine {g : ℕ → ℝ} {a : Train} {j : ℕ → ℕ} (hc : Timing.Chain a x j C)
    (hg : ∃ c > 0, ∀ᶠ i in atTop, |g i| ≤ exp (-(c*tape a j i))) :
    ∀ᶠ i in atTop, |g i| ≤ exp (-decimal i)/10 := by
  obtain ⟨c,hc',hh⟩ := hg
  filter_upwards [hh,enough hc (half_pos hc')] with i hi hm
  refine hi.trans ?_
  have he : log 10 ≤ decimal i :=
    le_mul_of_one_le_left (log_nonneg (by norm_num : (1:ℝ) ≤ 10)) (by simp)
  rw [show exp (-decimal i)/10 = exp (-decimal i - log 10) by
    rw [exp_sub,exp_log (by norm_num : (0:ℝ) < 10)]]
  exact exp_le_exp.mpr (by linarith)

theorem early_precision : ∃ c > 0, ∀ᶠ i in atTop,
    |b.P i+hit ((1+gaussMap^[i] x)^2)| ≤ exp (-(c*tape b.a b.j i)) := by
  obtain ⟨c,hc,he⟩ := sharp (f := fun i =>
    number b.a b.θ (b.w.hit (b.j i))-hit ((1+gaussMap^[i] x)^2)) b.chain b.track.toControlled (by
      intro s e
      obtain ⟨_,h⟩ := b.record.values b.chain b.track.full b.clear e
      exact h.hit.eq_of_sub (read_hit h.raw h.lower) rfl)
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with i hi
  rwa [P,neg_add_eq_sub,abs_sub_comm]

theorem late_precision : ∃ c > 0, ∀ᶠ i in atTop,
    |b.E i-Pencil.era ((1+gaussMap^[i] x)^2)| ≤ exp (-(c*tape b.a b.j i)) := by
  apply sharp b.chain b.track.toControlled
  intro s e
  obtain ⟨_,h⟩ := b.record.values b.chain b.track.full b.clear e
  exact h.era.eq_of_sub (read_era h.raw h.lower) rfl

theorem early_error : ∀ᶠ i in atTop,
    |b.P i+hit ((1+gaussMap^[i] x)^2)| ≤ exp (-decimal i)/10 :=
  fine b.chain b.early_precision

theorem late_error : ∀ᶠ i in atTop,
    |b.E i-Pencil.era ((1+gaussMap^[i] x)^2)| ≤ exp (-decimal i)/10 :=
  fine b.chain b.late_precision
end Logbook

def crosscheck (b : Logbook A C x) (c : Logbook A' C' y) (i j : ℕ) :=
  Calibration.residual (b.P i) (c.E j)

theorem synchronous (b : Logbook A C x) (c : Logbook A' C' x) (hx : Point x) :
    ∀ᶠ i in atTop, |b.P i-inferred (c.E i)*c.E i| ≤ 11/30*exp (-decimal i) ∧
      |crosscheck b c i i| < 1/10^(i+1) := by
  filter_upwards [b.early_error,c.late_error] with i hp he
  have ht := (hx.iter i).1
  have hq : 1+gaussMap^[i] x ∈ Ioc (1:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hu := Calibration.accuracy (c.E_gt i) (reciprocal hq).1 hp he
  have he' := c.E_gt i
  obtain ⟨hv,ha⟩ := Calibration.recover he'
  have hh := conditioning (b.P_pos i).le (one_pos.trans he') (Ioo_subset_Ioc_self hv) ha
  rw [← decimal_radius i,crosscheck]
  constructor <;> linarith only [hu,hh.2,exp_pos (-decimal i)]

theorem test_bound (b : Logbook A C x) (c : Logbook A' C' y) (hx : Point x) :
    ∀ᶠ i in atTop, ∀ j, 8*log 2*|b.rank i-c.rank j| ≤
      4*|crosscheck b c i j|+11/30*exp (-decimal i) := by
  filter_upwards [synchronous b b hx] with i hi j
  have he := c.E_gt j
  obtain ⟨hv,ha⟩ := Calibration.recover he
  have hh := conditioning (b.P_pos i).le (one_pos.trans he) (Ioo_subset_Ioc_self hv) ha
  refine (rank_bound (b.E_gt i) he).trans ((abs_sub_le _ (b.P i) _).trans ?_)
  rw [abs_sub_comm _ (b.P i),crosscheck]
  linarith only [hi.1,hh.1]

/-- The early input to the test is observable without knowing the
sweep index: it is the last negative crossing strictly before the bit. -/
theorem Actual.precursor {g : Weaver.Metric} {b : Logbook A C x} (p : Actual g b)
    (f : Axes b) (k : ℕ) :
    IsGreatest (f.hits g (b.beat k)) (b.pulse (b.j k)) ∧
    b.P k = -(f.signal g (b.pulse (b.j k))).re ∧ b.E k = (f.signal g (b.beat k)).re := by
  have ht (i) := b.geodesic.zero.ge.trans (b.w.begin i)
  obtain ⟨hi,hh,hu⟩ := b.paired_event k
  refine ⟨⟨⟨b.hit_in _,hh,(p.encounters f (b.hit_in _)).2.mpr ⟨_,hi,rfl⟩⟩,?_⟩,
    congrArg Neg.neg (p.real_axis f (ht _)).1.symm,(p.real_axis f (b.bit_pos k).le).1.symm⟩
  rintro r ⟨hr,hlt,hc⟩
  obtain ⟨i,_,rfl⟩ := (p.encounters f hr).2.mp hc
  have hs : StrictMono b.pulse := fun i j hij =>
    b.geodesic.strict (ht i) (ht j) ((b.record.chronology b.chain b.track.full).1 hij)
  exact hs.monotone (Nat.le_of_lt_succ (hs.lt_iff_lt.mp (hlt.trans hu)))

end
end Tidal.Letter
