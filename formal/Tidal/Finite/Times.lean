import Tidal.Finite.Flow

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Flux State Selection
open scoped Classical

/-! The returns and the intervening turning points vary continuously.
The sign at the next crest traps the next return. Reversal prevents a
pair of successive returns from coalescing. -/

variable {ι : Type} {u : Ultrafilter ι} {a : ι → Train} {b : Train}

theorem beyond (b : Train) (j : ℕ) : b.o.p (b.z j)*b.o.s (crest b (j+1)) < 0 := by
  have h := (b.chain (j+1)).inside _ (Pulse.top b (j+1)).1
  have hr := (b.chain j).reversal
  rcases mul_neg_iff.mp hr with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact mul_neg_of_pos_of_neg hp (neg_of_mul_pos_right h hq.le)
  exact mul_neg_of_neg_of_pos hp (pos_of_mul_pos_right h hq.le)

namespace Nearby
variable (m : Nearby u a b)
include m

theorem returns (j : ℕ) : Tendsto (fun i => (a i).z j) u (𝓝 (b.z j)) := by
  induction j with
  | zero => simp only [m.initial,m.zero]; exact tendsto_const_nhds
  | succ j ih =>
    let t := crest b (j+1)
    have hb : b.z j < t := (b.chain j).ordered.trans (Pulse.top b (j+1)).1.1
    have ht : 0 ≤ t := (m.first.ge.trans (b.starts _)).trans hb.le
    have hp : Tendsto (fun i => (a i).o.p ((a i).z j)) u (𝓝 (b.o.p (b.z j))) :=
      tendsto_pi_nhds.mp (m.chart_lim ih (.of_forall fun i => m.nonneg i _)) 2
    have hs : Tendsto (fun i => (a i).o.s t) u (𝓝 (b.o.s t)) :=
      tendsto_pi_nhds.mp (m.chart_lim tendsto_const_nhds (.of_forall fun _ => ht)) 1
    have hu : ∀ᶠ i in u, (a i).z (j+1) ∈ Icc ((a i).z j) t := by
      filter_upwards [ih.eventually_lt_const hb,(hp.mul hs).eventually_lt_const (beyond b j)]
        with i hi hh
      exact ⟨((a i).chain j).ordered.le,le_of_not_gt fun h =>
        hh.not_ge (((a i).chain j).sign t ⟨hi.le,h.le⟩)⟩
    obtain ⟨s,⟨hl,hr⟩,he⟩ := window ih tendsto_const_nhds hu
    have hc := m.chart_lim he (.of_forall fun i => m.nonneg i _)
    have hq : Tendsto (fun i => (a i).o.p ((a i).z (j+1))) u (𝓝 (b.o.p s)) :=
      tendsto_pi_nhds.mp hc 2
    have h0 : b.o.s s = 0 := tendsto_nhds_unique (tendsto_pi_nhds.mp hc 1)
      (tendsto_const_nhds.congr' (.of_forall fun i => ((a i).chain (j+1)).left.symm))
    have hne : b.z j ≠ s := by
      intro h
      have ha := le_of_tendsto (hp.mul hq) (.of_forall fun i => ((a i).chain j).reversal.le)
      rw [← h,← sq] at ha
      exact (sq_pos_of_ne_zero (b.o.simple (b.starts _) (b.chain j).left)).not_ge ha
    rcases lt_trichotomy s (b.z (j+1)) with h|h|h
    · have hn := (b.chain j).inside _ ⟨hl.lt_of_ne hne,h⟩
      simp [h0] at hn
    · exact h ▸ he
    have hn := (b.chain (j+1)).inside _ ⟨h,hr.trans_lt (Pulse.top b (j+1)).1.2⟩
    simp [h0] at hn

theorem peaks (j : ℕ) : Tendsto (fun i => crest (a i) j) u (𝓝 (crest b j)) := by
  obtain ⟨s,hs,he⟩ := window (m.returns j) (m.returns (j+1))
    (.of_forall fun i => Ioo_subset_Icc_self (Pulse.top (a i) j).1)
  have hc := m.chart_lim he (.of_forall fun i =>
    (m.nonneg i _).trans (Pulse.top (a i) j).1.1.le)
  have hz : b.o.p s = 0 := tendsto_nhds_unique (tendsto_pi_nhds.mp hc 2)
    (tendsto_const_nhds.congr' (.of_forall fun i => (Pulse.top (a i) j).2.symm))
  have h := (oriented b j).injOn hs (Ioo_subset_Icc_self (Pulse.top b j).1)
    (by rw [hz,(Pulse.top b j).2])
  exact h ▸ he

theorem beginnings (j : ℕ) : Tendsto (fun i => beginAt (a i) j) u (𝓝 (beginAt b j)) := by
  cases j with
  | zero => simpa [beginAt] using m.returns 0
  | succ j => simpa only [begin_succ] using m.peaks j

end Nearby

end
end Tidal.Finite
