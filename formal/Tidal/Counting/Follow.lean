import Tidal.Counting.Strip

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

def body (a : Train) (θ : ℝ → ℝ) (t : ℝ) := pose a.o t (θ t)
def mark (a : Train) (θ : ℝ → ℝ) (t : ℝ) := signal (body a θ t)
def gauge (a : Train) (j : ℕ) (θ : ℝ → ℝ) (t : ℝ) := (origin a j).y (body a θ t).h
def Flying (o : Orbit) (θ : ℝ → ℝ) (δ t : ℝ) :=
  δ ≤ |sin (θ t)| ∧ ∃ v, |v| ≤ 1 ∧ HasDerivAt θ (o.R t*v) t

structure Through (a : Train) (j : ℕ) (θ : ℝ → ℝ) (δ : ℝ) : Prop where
  test : Verified a j δ
  speed : ∀ t ∈ arc a j, Flying a.o θ δ t

variable {a : Train} {θ : ℝ → ℝ} {j : ℕ} {t v δ : ℝ}

theorem dy (ht : t ∈ arc a j) (hv : HasDerivAt θ (a.o.R t*v) t) :
    HasDerivAt (gauge a j θ) (rateY (origin a j) (body a θ t) v) t :=
  (((angle_deriv (active ht) hv).1.const_mul (origin a j).P).div_const (2*(origin a j).H))

theorem pass_not_done {r : Polar} (h : passage r) : ¬finish r :=
  fun he => (zero_lt_one.trans he.2).not_ge h.2.le

namespace Through
variable (h : Through a j θ δ)
include h

theorem inspect (ht : t ∈ arc a j) :
    ∃ v, HasDerivAt θ (a.o.R t*v) t ∧ check (origin a j) (body a θ t) v := by
  obtain ⟨hp,v,hv,hθ⟩ := h.speed _ ht
  exact ⟨v,hθ,h.test.point t (θ t) v ht hp hv⟩

theorem endpoints :
    let x := origin a j
    let y := gauge a j θ
    (j ≠ 0 → y (beginAt a j) < 0) ∧ 0 < x.mid ∧ x.mid < y (crest a j) ∧
      (1/2 < a.r j → x.mid < x.stop ∧ x.stop < y (crest a j)) := by
  have he := (contains a j).1.trans (contains a j).2
  exact ⟨fun hj => h.test.left hj _ (h.speed _ (left_mem_Icc.mpr he)).1,
    h.test.right _ (h.speed _ (right_mem_Icc.mpr he)).1⟩

theorem cont : ContinuousOn (mark a θ) (arc a j) ∧ ContinuousOn (gauge a j θ) (arc a j) := by
  constructor
  · intro t ht
    obtain ⟨v,hθ,hi,_⟩ := h.inspect ht
    have hp := (a.o.flow _ (active ht)).hp
    have hz := (angle_deriv (active ht) hθ).2
    have hs := imag_deriv (dS (active ht) hθ hi)
    exact ((hp.mul hz).mul hs).continuousAt.continuousWithinAt
  intro t ht
  obtain ⟨v,hθ,_⟩ := h.inspect ht
  exact (dy ht hθ).continuousAt.continuousWithinAt

theorem mid : Ascends (gauge a j θ) (origin a j).mid (beginAt a j) (crest a j) := by
  refine ⟨h.cont.2,fun t ht he => ?_⟩
  obtain ⟨v,hθ,_,_,_,hh,_⟩ := h.inspect ht
  exact ⟨_,(hh he).2,dy ht hθ⟩

theorem at_pass (ht : t ∈ arc a j) (he : passage (body a θ t)) :
    ∃ v, HasDerivAt θ (a.o.R t*v) t ∧ Before (origin a j) (body a θ t) v := by
  obtain ⟨v,hθ,_,hc,_⟩ := h.inspect ht
  exact ⟨v,hθ,(hc (.inl (.inl he))).resolve_right fun h => pass_not_done he h.1⟩

theorem at_end (ht : t ∈ arc a j) (he : finish (body a θ t)) :
    ∃ v, HasDerivAt θ (a.o.R t*v) t ∧ After (origin a j) (body a θ t) v := by
  obtain ⟨v,hθ,_,hc,_⟩ := h.inspect ht
  exact ⟨v,hθ,(hc (.inl (.inr he))).resolve_left fun h => pass_not_done h.1 he⟩

theorem transverse (ht : t ∈ arc a j) (he : event (body a θ t)) :
    ∃ d ≠ 0, HasDerivAt (fun u => (S (body a θ u)).im) d t := by
  obtain ⟨v,hθ,hi,hc,_⟩ := h.inspect ht
  refine ⟨_,?_,imag_deriv (dS (active ht) hθ hi)⟩
  rcases hc (.inl he) with h|h
  · exact right_ne_zero_of_mul h.2.1.ne'
  exact right_ne_zero_of_mul h.2.1.ne

end Through

end
end Tidal.Pulse
