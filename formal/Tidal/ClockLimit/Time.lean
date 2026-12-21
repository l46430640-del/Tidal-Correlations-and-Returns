import Tidal.ClockLimit.Instrument

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open FreeFall
open Tidal.Frame (Axis)
open Focus
open scoped Matrix

/-- False is an area normal, true a timelike geodesic with its three
canonical momenta. In both cases time runs from the common marked slice. -/
def elapsed (s : Model) (d : Bool) (b : Launch) :=
  if d then FreeFall.elapsed s (track s b.1 b.2) (tangentAt s b.1 b.2) else Replica.elapsed s (b.2 0)

def clockRate (s : Model) (d : Bool) (b : Launch) (t : ℝ) := rate s.K d (input s d b t)
def signal (s : Model) (d : Bool) (b : Launch) (t : ℝ) (i j : Fin 3) := tide s.K d (input s d b t) i j
def lifetime (s : Model) (d : Bool) (b : Launch) := limUnder atTop (elapsed s d b)
def left (s : Model) (d : Bool) (b : Launch) (t : ℝ) := lifetime s d b - elapsed s d b t

theorem zero (s : Model) (d : Bool) (b : Launch) : elapsed s d b s.A = 0 := by
  cases d <;> simp [elapsed,FreeFall.elapsed,Tidal.Frame.primitive,Replica.elapsed]

theorem derivative (s : Model) (d : Bool) (b : Launch) (ht : s.A ≤ t) :
    HasDerivAt (elapsed s d b) (clockRate s d b t) t := by
  cases d
  · rw [clockRate,(normal ..).1]
    exact Replica.delapsed ..
  exact (free s b.1 b.2).delapsed ht

theorem increasing (s : Model) (d : Bool) (b : Launch) :
    StrictMonoOn (elapsed s d b) (Ici s.A) := by
  cases d
  · refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun _ _ => (Replica.delapsed s (b.2 0) _).continuousAt.continuousWithinAt) ?_
    intro x _
    rw [show elapsed s false b = Replica.elapsed s (b.2 0) from rfl,(Replica.delapsed ..).deriv]
    exact s.Npos _
  exact (free s b.1 b.2).strict

theorem watched (s : Model) (d : Bool) (b : Launch) (ha : s.A ≤ A) :
    ∃ x r w, ∀ B > A, Watch s A B x (elapsed s d b) r w := by
  cases d
  · refine ⟨fun _ => b.2 0,fun _ => 0,fun t => s.N (t,b.2 0),fun B _ => ?_⟩
    exact ⟨continuousOn_const,fun t _ => (Replica.delapsed s (b.2 0) t).continuousAt.continuousWithinAt,
      continuousOn_const,(s.smooth_N.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn,
      fun t _ => hasDerivAt_const t _,fun _ _ => Replica.delapsed ..,fun _ _ => by simp⟩
  exact ⟨_,_,_,fun B _ => observer (free s b.1 b.2) ha B⟩

theorem bound (s : Model) (d : Bool) (b : Launch) (ha : s.A ≤ A)
    (hε : 0 < ε) (h : ∀ x ∈ Icc 0 s.P, 3/ε < s.theta (A,x)) :
    Tendsto (elapsed s d b) atTop (𝓝 (lifetime s d b)) ∧
      ∀ t ≥ A, left s d b t ∈ Ioo 0 ε := by
  obtain ⟨z,hz,hk,hm⟩ := minimum s A
  obtain ⟨b',c,hc⟩ := collar s A hk
  obtain ⟨x,r,w,hw⟩ := watched s d b ha
  have hi := (increasing s d b).mono (Ici_subset_Ici.mpr ha)
  obtain ⟨ht,hh,hl⟩ := Watch.lifetime hi hw hc hk hm
  refine ⟨ht,fun t hut => ⟨sub_pos.mpr (hh t hut),?_⟩⟩
  exact lt_of_le_of_lt ((sub_le_sub_left (hi.monotoneOn (mem_Ici.mpr le_rfl) hut hut) _).trans hl)
    (div_lt_iff₀ hk |>.mpr (by linarith only [gap_pos hc hk,(div_lt_iff₀ hε).mp (h z hz)]))

end
end Tidal.ClockLimit
