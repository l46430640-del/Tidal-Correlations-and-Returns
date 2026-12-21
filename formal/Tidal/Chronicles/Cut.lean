import Tidal.Chronicles.Enumeration
import Tidal.Images.Events

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

/-- The sweep number inferred from a physical event time. -/
def slot (R : ℕ → ℝ) (d t : ℝ) := Timing.index R (t-d)

theorem strict {S : Set ℝ} (s : Stream a R S F) :
    ∀ᶠ i in atTop, ∀ j > i, R i < R j := by
  filter_upwards [s.counts] with i hi j hj
  have hh := s.inside i
  exact hi.1.trans_le (arc_order hj (right_mem_Icc.mpr (hh.1.trans hh.2)) (s.inside _))

theorem identifies {S : Set ℝ} (s : Stream a R S F) (d : ℝ) :
    ∀ᶠ i in atTop, slot R d (R i+d) = i := by
  have hm := (s.lists univ).monotone
  have hd := (s.lists univ).diverges
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually (strict s),eventually_gt_atTop 0]
    with i hi hp
  rw [slot,add_sub_cancel_right]
  exact le_antisymm (le_of_not_gt fun h => ((Timing.index_iff hm hd).mp h).false)
    (by have he := (Timing.index_iff hm hd).mpr (hi i (by omega)); omega)

theorem covers (s : Live a d R E F) :
    ∀ᶠ t in atTop, t ∈ E ↔ t ∈ range (fun i => R i+d) := by
  have hs : Stream a R (since d E) (shift d F) := s
  have hd : Tendsto (fun y => y-d) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-d) tendsto_id
  filter_upwards [hd.eventually (Passage.arc_late a hs.counts),
    hd.eventually (eventually_ge_atTop (a.z 0))] with t he hz
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := Pulse.cover hz
    have ht' : t-d ∈ since d E := by change t-d+d ∈ E; rwa [sub_add_cancel]
    exact ⟨i,by change R i+d = t; rw [← ((he i hi).2 _ hi).mp ht',sub_add_cancel]⟩
  rintro ⟨i,rfl⟩
  rw [add_sub_cancel_right] at he
  exact ((he _ (hs.inside i)).2 _ (hs.inside i)).mpr rfl

theorem eventual (s : Live a d R E F) {P : ℕ → Prop} (hp : ∀ᶠ i in atTop, P i) :
    ∀ᶠ t in atTop, ∀ i, R i+d = t → P i := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hp
  have hm := (Stream.lists s univ).monotone
  filter_upwards [eventually_gt_atTop (R k+d)] with t ht i hi
  apply hk
  exact le_of_not_gt fun hl => ht.not_ge (hi ▸ add_le_add_left (hm hl.le) d)

end
end Tidal.Chronicles
