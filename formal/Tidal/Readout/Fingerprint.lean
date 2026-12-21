import Tidal.Readout.Rules
import Tidal.Dial.Five

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

structure Reading where
  P : ℝ
  V : ℝ
  lo : ℝ
  mid : ℝ
  hi : ℝ

def measure (N : Mat) : Reading :=
  ⟨power N,power (N^2),Dial.small N,Dial.middle N,Dial.large N⟩

def Reading.decode (d : Reading) :=
  Five.read (√d.P) (√d.V) (√d.lo) (√d.mid) (√d.hi)

def Reading.fast (d : Reading) := 2*(d.lo+d.hi) ≤ d.P

def Reading.year (d : Reading) := log d.decode.clearance/2

theorem five (hq : 1 < Dial.q N) {u v w : ℂ}
    (hs : Spectral.Sorted (Dial.I N) (Dial.J N) v u w) :
    measure N = ⟨power N,power (N^2),‖u‖^2,‖v‖^2,‖w‖^2⟩ := by
  obtain ⟨hu,hw⟩ := Dial.ordered hs
  rw [measure,hu,middle_sorted N hq hs,hw]

theorem decode (hq : 1 < Dial.q N) :
    (measure N).decode = Five.result N := by
  obtain ⟨v,u,w,hs⟩ := Spectral.sorted (Dial.I N) (Dial.J N)
  rw [five hq hs]
  simp only [Reading.decode,sqrt_sq (norm_nonneg _)]
  exact Five.factor N hq hs

theorem extracts (hq : 1 < Dial.q N) :
    (measure N).year = Cost.area N ∧
    (measure N).decode.phase = Tilt.phase N ∧
    (measure N).decode.duration = Dial.time N ∧
    ((measure N).fast ↔ Dial.fast N) := by
  rw [Reading.year,decode hq]
  exact ⟨rfl,congrArg (· - 1) (same_shape _ (shape_regular _ hq)),rfl,Iff.rfl⟩

def Reading.From (d : Reading) (N : Mat) :=
  ∃ u v w : ℂ, Spectral.Sorted (Dial.I N) (Dial.J N) v u w ∧
    d = ⟨power N,power (N^2),‖u‖^2,‖v‖^2,‖w‖^2⟩

theorem exists_five (N : Mat) : ∃ d : Reading, d.From N := by
  obtain ⟨v,u,w,hs⟩ := Spectral.sorted (Dial.I N) (Dial.J N)
  exact ⟨_,u,v,w,hs,rfl⟩

variable {d : Reading}

theorem Reading.From.regular (hd : d.From N) (hq : 1 < Dial.q N) : d = measure N := by
  obtain ⟨_,_,_,hs,rfl⟩ := hd
  exact (five hq hs).symm

/-- All matrices, including a zero root, a repeated root or the zero report. -/
theorem Reading.From.clearance (hd : d.From N) : d.decode.clearance = Cost.clearance N := by
  obtain ⟨u,v,w,hs,rfl⟩ := hd
  simp only [Reading.decode,Five.read,sqrt_sq (norm_nonneg _),sq_sqrt (Precision.pos N)]
  exact gap_clearance N (gaps_sorted N hs)

theorem Reading.From.year_eq (hd : d.From N) : d.year = Cost.area N := by
  rw [Reading.year,hd.clearance,Cost.area]

theorem Reading.From.branch (hd : d.From N) : d.fast ↔ Dial.fast N := by
  obtain ⟨_,_,_,hs,rfl⟩ := hd
  rw [Dial.fast,Dial.total,(Dial.ordered hs).1,(Dial.ordered hs).2]
  exact Iff.rfl

end
end Tidal.Readout
