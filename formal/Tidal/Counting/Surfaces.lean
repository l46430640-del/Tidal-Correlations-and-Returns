import Tidal.Counting.Follow

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

variable {a : Train} {θ : ℝ → ℝ} {j : ℕ} {t u δ : ℝ}

def Pass (a : Train) (j : ℕ) (θ : ℝ → ℝ) (t : ℝ) := t ∈ arc a j ∧ passage (body a θ t)
def Ended (a : Train) (j : ℕ) (θ : ℝ → ℝ) (t : ℝ) := t ∈ arc a j ∧ finish (body a θ t)

theorem zero {r : Polar} (he : (S r).im = 0) : signal r = 0 := by simp [signal,he]

namespace Through
variable (h : Through a j θ δ)
include h

theorem fast_pass (ht : t ∈ arc a j) (hy : gauge a j θ t ∈ Icc 0 (origin a j).mid)
    (hz : mark a θ t = 0) : passage (body a θ t) ∧ Up (mark a θ) t := by
  obtain ⟨v,hθ,hi,hc,_⟩ := h.inspect ht
  have he := (hc (.inr ⟨⟨hy.1,.inl hy.2⟩,hz⟩)).resolve_right fun he => hy.2.not_gt he.2.2.2.1.1
  exact ⟨he.1,_,he.2.1,dsignal (active ht) hθ hi he.1.1⟩

theorem fast_end (hr : 1/2 < a.r j) (ht : t ∈ arc a j)
    (hy : gauge a j θ t ∈ Icc (origin a j).mid (origin a j).stop)
    (hz : -mark a θ t = 0) : finish (body a θ t) ∧ Up (fun u => -mark a θ u) t := by
  obtain ⟨v,hθ,hi,hc,_⟩ := h.inspect ht
  have hb : zone (origin a j) (body a θ t) :=
    ⟨h.endpoints.2.1.le.trans hy.1,.inr ⟨hr,hy.2⟩⟩
  have he := (hc (.inr ⟨hb,neg_eq_zero.mp hz⟩)).resolve_left fun he => hy.1.not_gt he.2.2.2
  exact ⟨he.1,_,neg_pos.mpr he.2.1,(dsignal (active ht) hθ hi he.1.1).neg⟩

theorem strip :
    Strip (gauge a j θ) (mark a θ) 0 (origin a j).mid (beginAt a j) (crest a j) := by
  refine ⟨⟨h.cont.2,?_⟩,h.mid,h.cont.1,h.endpoints.2.1,?_,?_,
    fun _ ht hy hz => (h.fast_pass ht hy hz).2⟩
  · intro t ht hy
    obtain ⟨v,hθ,_,_,he,_⟩ := h.inspect ht
    exact ⟨_,(he hy).2,dy ht hθ⟩
  · intro t ht hy
    obtain ⟨_,_,_,_,he,_⟩ := h.inspect ht
    exact (he hy).1
  intro t ht hy
  obtain ⟨_,_,_,_,_,he,_⟩ := h.inspect ht
  exact (he hy).1

theorem reverse (hr : 1/2 < a.r j) :
    Strip (gauge a j θ) (fun t => -mark a θ t) (origin a j).mid
      (origin a j).stop (beginAt a j) (crest a j) := by
  refine ⟨h.mid,⟨h.cont.2,?_⟩,h.cont.1.neg,(h.endpoints.2.2.2 hr).1,?_,?_,
    fun _ ht hy hz => (h.fast_end hr ht hy hz).2⟩
  · intro t ht hy
    obtain ⟨v,hθ,_,_,_,_,he⟩ := h.inspect ht
    exact ⟨_,(he hr hy).2,dy ht hθ⟩
  · intro t ht hy
    obtain ⟨_,_,_,_,_,he,_⟩ := h.inspect ht
    exact neg_neg_of_pos (he hy).1
  intro t ht hy
  obtain ⟨_,_,_,_,_,_,he⟩ := h.inspect ht
  exact neg_pos.mpr (he hr hy).1

theorem single (ht : Pass a j θ t) (hu : Pass a j θ u) : t = u := by
  obtain ⟨_,_,_,_,hy⟩ := h.at_pass ht.1 ht.2
  obtain ⟨_,_,_,_,hy'⟩ := h.at_pass hu.1 hu.2
  exact h.strip.unique ht.1 hu.1 (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hy')
    (zero ht.2.1) (zero hu.2.1)

theorem single_end (ht : Ended a j θ t) (hu : Ended a j θ u) : t = u := by
  obtain ⟨_,_,_,_,hr,hy,_⟩ := h.at_end ht.1 ht.2
  obtain ⟨_,_,_,_,_,hy',_⟩ := h.at_end hu.1 hu.2
  exact (h.reverse hr).unique ht.1 hu.1 (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hy')
    (neg_eq_zero.mpr (zero ht.2.1)) (neg_eq_zero.mpr (zero hu.2.1))

theorem passage_once (hj : j ≠ 0) : ∃! t, Pass a j θ t := by
  obtain ⟨t,ht,hy,hz⟩ := h.strip.crosses ((contains a j).1.trans (contains a j).2)
    (h.endpoints.1 hj) h.endpoints.2.2.1
  have hp : Pass a j θ t := ⟨ht,(h.fast_pass ht hy hz).1⟩
  exact ⟨t,hp,fun _ hu => h.single hu hp⟩

theorem end_once (hj : j ≠ 0) : (∃! t, Ended a j θ t) ↔ 1/2 < a.r j := by
  constructor
  · rintro ⟨t,⟨ht,he⟩,_⟩
    obtain ⟨_,_,_,_,hr,_⟩ := h.at_end ht he
    exact hr
  intro hr
  obtain ⟨t,ht,hy,hz⟩ := (h.reverse hr).crosses ((contains a j).1.trans (contains a j).2)
    ((h.endpoints.1 hj).trans h.endpoints.2.1) (h.endpoints.2.2.2 hr).2
  have hp : Ended a j θ t := ⟨ht,(h.fast_end hr ht hy hz).1⟩
  exact ⟨t,hp,fun _ hu => h.single_end hu hp⟩

theorem earlier (ht : Pass a j θ t) (hu : Ended a j θ u) : t < u := by
  obtain ⟨_,_,_,_,_,hy⟩ := h.at_pass ht.1 ht.2
  obtain ⟨_,_,_,_,_,⟨hy',_⟩,_⟩ := h.at_end hu.1 hu.2
  change gauge a j θ t < _ at hy
  change _ < gauge a j θ u at hy'
  rcases lt_trichotomy t u with e|rfl|e
  · exact e
  · exact (hy.not_ge hy'.le).elim
  exact (hy.not_ge (h.mid.forward hu.1 ht.1 e hy'.le).le).elim

end Through

end
end Tidal.Pulse
