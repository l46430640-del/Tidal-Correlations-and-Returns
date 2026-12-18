import Tidal.Plateau.Interval

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor

variable {A₀ C x : ℝ} {b : Logbook A₀ C x} {t : ℝ} {i : ℕ}

theorem order {f g : ℝ → ℝ} {l u a d r s : ℝ}
    (h : Strip f g l u a d)
    (hr : r ∈ Icc a d) (hs : s ∈ Icc a d)
    (hf : l ≤ f r) (hf' : f s ≤ u) (h₁ : r < s) (hg : 0 ≤ g r) : 0 < g s := by
  have ha : Ascends g 0 r s :=
    ⟨h.cont.mono (Icc_subset_Icc hr.1 hs.2),fun v hv =>
      h.zero _ (Icc_subset_Icc hr.1 hs.2 hv) (h.ordered hr hs hf hf' v hv)⟩
  exact ha.forward (left_mem_Icc.mpr h₁.le) (right_mem_Icc.mpr h₁.le) h₁ hg

/-- The signed imaginary part is nonnegative between the two ties,
even when the perturbed sweep is not in the limit. -/
theorem sign (ht : t ∈ b.band i) : 0 ≤ signal (body b.a b.θ t) := by
  have h := b.track.full (b.j i)
  have hp := b.record.hit _ (b.paired_event i).1
  have he := b.record.bit i
  rcases le_total (gauge b.a (b.j i) b.θ t) (origin b.a (b.j i)).mid with hl|hl
  · obtain ⟨_,_,_,_,hy,_⟩ := h.at_pass hp.1 hp.2
    rcases ht.1.eq_or_lt with rfl|hlt
    · exact (Pulse.zero hp.2.1).ge
    exact (order h.strip hp.1 (b.within_arc ht) hy.le hl hlt (Pulse.zero hp.2.1).ge).le
  obtain ⟨_,_,_,_,hr,⟨_,hy⟩,_⟩ := h.at_end he.1 he.2
  rcases ht.2.eq_or_lt with rfl|hlt
  · exact (Pulse.zero he.2.1).ge
  by_contra! hn
  have hh := order (h.reverse hr) (b.within_arc ht) he.1 hl hy.le hlt (neg_nonneg.mpr hn.le)
  exact (Pulse.zero he.2.1).not_lt (neg_pos.mp hh)

end Sensor

end
end Tidal.Letter
