import Tidal.Data.Arcs
import Tidal.Data.Geometry
import Tidal.Data.Patch
import Tidal.Data.Horizon

open Set Filter Topology Real
namespace Tidal.Data
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Two causally separated tubes. All points reached by a signal
from a launch arc have a full backward characteristic cone in
the open plateau. Sine tests are invariant under deck shifts. -/

open Flux Selection Shadow
variable {r t s x y β δ d ε l σ C : ℝ} {θ : ℝ → ℝ} {u : Base} {o : Orbit} {a : Train}

def strip (o : Orbit) (β r t x : ℝ) :=
  2*r + budget o o.a - budget o t < β*sin x

def coneAt (o : Orbit) (t x : ℝ) :=
  {a : ℝ × ℝ | a.1 ∈ Icc o.a t ∧ |a.2-x| ≤ budget o a.1-budget o t}

theorem signed (hβ : |β| = 1) (x y : ℝ) : β*sin x-β*sin y ≤ |x-y| := by
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,hβ,one_mul]
  exact abs_sin_sub_sin_le ..

theorem cone_subset (hβ : |β| = 1) (h : strip o β r t x) {a : ℝ × ℝ} (ha : a ∈ coneAt o t x) :
    strip o β r a.1 a.2 := by
  have hh := signed hβ x a.2
  rw [abs_sub_comm] at hh
  unfold strip at *
  linarith only [h,hh,ha.2]

theorem protect (hβ : |β| = 1) (hb : budget o o.a < r) (ht : o.a ≤ t)
    (hs : 4*r ≤ β*sin (θ o.a)) (h : Path o θ) :
    3*r < β*sin (θ t) ∧ strip o β r t (θ t) := by
  have hd := h le_rfl ht
  have he := signed hβ (θ o.a) (θ t)
  rw [abs_sub_comm] at he
  have hp : 0 < budget o t := reach_pos _
  unfold strip
  constructor <;> linarith only [hp,he,hd,hs,hb]

theorem separate {ϑ : ℝ → ℝ} (hr : 0 < r)
    (h : 3*r < sin (θ t)) (h' : sin (ϑ s) < -3*r) :
    6*r < |sin (θ t) - sin (ϑ s)| ∧ θ t ≠ ϑ s := by
  constructor
  · linarith [le_abs_self (sin (θ t)-sin (ϑ s))]
  · intro he
    rw [he] at h
    linarith

theorem launch_budget (ha : Launch a (datum u l)) : budget a.o a.o.a = reach (u 0) := by
  have he := ha.T_eq
  rw [datum_eq,Train.T,ha.zero] at he
  rw [budget,ha.start,he]; rfl

theorem cover_left (hr : 0 < r) (ha : Launch a (datum u l)) (hx : strip a.o 1 r a.o.a x)
    (c ε : ℝ) : Matches a.o u c l r ε x := by
  have hh : -r < sin x := by unfold strip at hx; linarith
  have he : Plateau r ε x 0 := by
    filter_upwards [off hr hh] with y hy
    simp only [show bump r y = 0 from hy,mul_zero]
  exact matches_plateau (by simpa only [add_zero] using ha) he c

theorem cover_right (hr : 0 < r) (ha : Launch a (datum u (l+ε)))
    (hx : strip a.o (-1) r a.o.a x) (c : ℝ) : Matches a.o u c l r ε x := by
  have hh : sin x < -2*r := by unfold strip at hx; linarith
  apply matches_plateau ha _ c
  filter_upwards [on_plateau hr hh] with y hy
  simp only [show bump r y = 1 from hy,mul_one]

/-- The constants, positive length set of expansions and profile
are fixed before choosing either observer or launch velocity. -/
structure Setup (δ d C σ : ℝ) (u : Base) : Prop where
  arcs : Arcs δ d
  positive : 1 ≤ C
  family : Family C σ u
  small : reach (u 0) < margin d

theorem setups (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Setup δ d C σ u := by
  obtain ⟨d,hd⟩ := arcs hδ
  obtain ⟨C,hc,hf⟩ := families
  obtain ⟨t,ht⟩ := eventually_atTop.1 (reach_small hd.buffer)
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,h⟩ := hf (max A t)
  exact ⟨u,σ,(le_max_left _ _).trans hu,hd,hc,h,ht _ ((le_max_right _ _).trans hu)⟩

namespace Setup
variable (h : Setup δ d C σ u)
include h

theorem left (ha : Launch a (datum u l)) (hx : θ a.o.a ∈ first d)
    (hp : Path a.o θ) (ht : a.o.a ≤ t) :
    3*margin d < sin (θ t) ∧ strip a.o 1 (margin d) t (θ t) := by
  simpa only [one_mul] using protect (β := 1) (by simp)
    ((launch_budget ha).trans_lt h.small) ht (by simpa using h.arcs.upper hx) hp

theorem right (ha : Launch a (datum u l)) (hx : θ a.o.a ∈ second d)
    (hp : Path a.o θ) (ht : a.o.a ≤ t) :
    sin (θ t) < -3*margin d ∧ strip a.o (-1) (margin d) t (θ t) := by
  obtain ⟨hb,he⟩ := protect (β := -1) (by simp)
    ((launch_budget ha).trans_lt h.small) ht (θ := θ) (by linarith [h.arcs.lower hx]) hp
  exact ⟨by linarith,he⟩

theorem initial_data (hl : l ∈ selected C σ u) (ε x : ℝ) (t : Rates) :
    let e : Jet := ⟨start u l (margin d) ε x,t,spatial u l (margin d) ε x⟩
    ricci e Axis.O Axis.O + ricci e Axis.X Axis.X + ricci e Axis.Y Axis.Y + ricci e Axis.B Axis.B = 0 ∧
    ricci e Axis.O Axis.X = 0 ∧ ricci e Axis.O Axis.Y = 0 ∧ ricci e Axis.O Axis.B = 0 ∧
    ricci e Axis.X Axis.O = 0 ∧ ricci e Axis.Y Axis.O = 0 ∧ ricci e Axis.B Axis.O = 0 :=
  (constraints (nonzero hl) h.arcs.buffer l ε x).normal t

end Setup

end
end Tidal.Data
