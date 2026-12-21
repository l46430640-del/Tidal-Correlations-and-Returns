import Tidal.Sundial.Sweep

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Belt
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux Residue Optics
open scoped Classical Filter
variable {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity} {t u C κ c : ℝ} {i : ℕ}

def drift (a : Train) (i : ℕ) := |a.T (i+1)|^3 * exp (-a.T i)

structure Ready (a : Train) (i : ℕ) (C : ℝ) : Prop extends Controlled a C where
  small : 2*drift a i ≤ a.v i
  scale : 2*Xi (a.T i) ≤ a.T i
  high : 8*log 4 ≤ Xi (a.T i)

theorem ready (ha : Controlled a C) : ∀ᶠ i in atTop, Ready a i C := by
  have hp : Tendsto (prev (fun _ => a) id) atTop atTop := a.diverges.comp (tendsto_sub_atTop_nat 1)
  filter_upwards [tiny_drift (.of_forall fun _ => ha) hp,a.diverges.eventually cheaper,
    (xi_top.comp a.diverges).eventually (eventually_ge_atTop (8*log 4))] with i hs he hh
  refine ⟨ha,le_trans ?_ hs,he,hh⟩
  change 2*drift a i ≤ 2*thin a i
  unfold drift thin
  gcongr
  exact a.time_mono.monotone (Nat.sub_le _ _)

/-- The radius in s scales with the instantaneous speed of a sweep. -/
structure Central (a : Train) (i : ℕ) (t C : ℝ) : Prop extends Ready a i C where
  arc : t ∈ Pulse.arc a i
  reach : 64*|a.o.s t| *a.H i ≤ Xi (a.T i)*a.v i

namespace Central
variable (h : Central a i t C)
include h

theorem segment (hu : u ∈ uIcc (a.z i) t) : Central a i u C := by
  obtain ⟨hx,he⟩ := inner h.arc hu
  exact ⟨h.toReady,hx,(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num)) ((a.vpos i).trans (a.vlt i)).le).trans h.reach⟩

theorem pos : 0 < Xi (a.T i) :=
  lt_of_lt_of_le (mul_pos (by norm_num) (log_pos (by norm_num))) h.high

theorem radius : 64*|a.o.s t| ≤ Xi (a.T i) :=
  le_of_mul_le_mul_right (h.reach.trans (mul_le_mul_of_nonneg_left (a.vlt i).le h.pos.le))
    ((a.vpos i).trans (a.vlt i))

theorem past (hl : 3*a.T i/4 ≤ a.o.T t) (hu : u ∈ uIcc (a.z i) t) :
    3*a.T i/4 ≤ a.o.T u := by
  rcases mem_uIcc.mp hu with hx|hx
  · exact le_trans (show 3*a.T i/4 ≤ a.T i by linarith [(h.late.sizes i).1])
      (a.o.T_le (a.starts i) hx.1)
  exact hl.trans (a.o.T_le (active h.arc) hx.1)

theorem constant (hl : 3*a.T i/4 ≤ a.o.T t) :
    |a.o.p t-a.o.p (a.z i)| ≤ drift a i ∧ |a.o.h t-a.H i| ≤ drift a i := by
  have hr (x) (hx : x ∈ uIcc (a.z i) t) :
      |a.o.j x| ≤ upperWall a.o x ∧ upperWall a.o x ≤ exp (-(a.T i/2)) := by
    obtain ⟨h₁,h₂⟩ := wall _ (active (h.segment hx).arc)
    exact ⟨h₁,h₂.trans (exp_le_exp.mpr (by
      linarith only [h.past hl hx,(h.segment hx).radius,h.scale,h.pos]))⟩
  have hb := duration h.tail (arc_slot (contains a i)) (arc_slot h.arc)
  have hv : |t-a.z i| ≤ |a.T (i+1)|^3 := by
    rwa [abs_of_nonneg (show 0 ≤ a.T (i+1) by unfold Train.T; linarith [(h.tail.large _ (a.starts (i+1))).1])]
  have he : exp (-a.T i) = exp (-(a.T i/2))^2 := by
    rw [sq,← exp_add]; congr 1; ring
  unfold drift
  rw [he]
  constructor
  · have hp (x) (hx : x ∈ uIcc (a.z i) t) :
        HasDerivAt a.o.p (-a.o.j x*upperWall a.o x) x := by
      convert! (a.o.flow x (active (h.segment hx).arc)).hp using 1
      unfold Orbit.j upperWall
      ring
    obtain ⟨x,hx,hh⟩ := mean hp
    rw [hh,abs_mul,abs_mul,abs_neg,abs_of_nonneg ((abs_nonneg _).trans (hr x hx).1)]
    refine mul_le_mul hv ?_ (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hr x hx).1)) (by positivity)
    rw [sq]
    exact mul_le_mul ((hr x hx).1.trans (hr x hx).2)
      (hr x hx).2 ((abs_nonneg _).trans (hr x hx).1) (exp_pos _).le
  obtain ⟨x,hx,hh⟩ := mean (t := a.z i) (u := t) (fun _ hx => a.o.dh (active (h.segment hx).arc))
  rw [Train.H,hh,abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (a.o.j x)),abs_of_pos (two_pos : (0:ℝ)<2)]
  refine mul_le_mul hv ?_ (by positivity) (by positivity)
  have hl := pow_le_pow_left₀ (abs_nonneg _) ((hr x hx).1.trans (hr x hx).2) 2
  rw [sq_abs] at hl
  linarith [sq_nonneg (a.o.j x)]


end Central

end
end Tidal.Belt
