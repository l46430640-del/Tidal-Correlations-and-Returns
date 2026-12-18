import Tidal.Zoom.Estimate
import Tidal.Taub.Kasner
import Tidal.Taub.Label
import Tidal.Instant.Interval

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

/-! Read the two possible transverse exponents from the central
speed. Choose a closer one; no bound on the inverse gap is needed. -/

def nearer (x : Core ℝ) (r : ℝ) := if |r-x.α| ≤ |r-x.β| then x.α else x.β

theorem choices (x : Core ℝ) (r : ℝ) :
    (nearer x r = x.α ∨ nearer x r = x.β) ∧
    |r-nearer x r| ≤ |r-x.α| ∧ |r-nearer x r| ≤ |r-x.β| := by
  unfold nearer
  split <;> simp [*,le_of_not_ge]

theorem sweep (a : Train) (j : ℕ) :
    let x := origin a j
    Sweep x.H x.P x.q x.k x.α x.β := by
  let x := origin a j
  obtain ⟨hr,hr',he⟩ := phase_eq (a.vpos j) (a.vlt j)
  change 2*x.H*x.r = |x.P| * (1+x.r^2) at he
  have hv : 0 < x.r := hr
  have hu : x.r < 1 := hr'
  have hh : 0 < x.H := (a.vpos j).trans (a.vlt j)
  have hp : 0 < |x.P| := a.vpos j
  change Sweep x.H x.P x.q x.k x.α x.β
  refine ⟨⟨(one_lt_div hv).mpr (by simpa using hu),by unfold Core.k; positivity,rfl,?_,?_⟩,hh,rfl⟩
  · unfold Core.β Core.q
    field_simp
  unfold Core.α Core.β Core.k Core.q
  field_simp
  linarith only [he]

theorem roots {x : Core ℝ} (e : Sweep x.H x.P x.q x.k x.α x.β) (r : ℝ) :
    0 < nearer x r ∧ 4*nearer x r*(1-nearer x r) = (x.P/x.H)^2 := by
  have hh := e.pos
  rw [div_pow,eq_div_iff (pow_pos hh _).ne']
  rcases (choices x r).1 with h|h <;> rw [h]
  · refine ⟨e.radius.trans e.gaps.2,?_⟩
    rw [show 1-x.α = x.β by linarith only [e.sum]]
    linarith only [e.equation]
  refine ⟨e.positive,?_⟩
  rw [show 1-x.β = x.α by linarith only [e.sum]]
  linarith only [e.equation]

def axis (a : Train) (j : ℕ) (t : ℝ) := nearer (origin a j) (a.o.n t/a.o.h t)

def approx (a : Train) (j : ℕ) (t θ : ℝ) : Profile :=
  let h := roots (x := origin a j) (sweep a j) (a.o.n t/a.o.h t)
  ⟨axis a j t,a.o.p (a.z j)/a.H j,tilt (a.o.s t) θ,spin (a.o.s t) θ,
    h.1,h.2,angle_unit ..⟩

def chartAt (a : Train) (c t θ : ℝ) : Chart := ⟨a.o,c,t,θ⟩

end
end Tidal.Zoom
