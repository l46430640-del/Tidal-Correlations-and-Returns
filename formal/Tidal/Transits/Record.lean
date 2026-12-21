import Tidal.Transits.Stream
import Tidal.Sharp.Resolution

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Spectral
variable {V : ℝ → Particle.Velocity} {R : ℕ → ℝ}

def reading (a : Train) (γ : ℝ → ℝ) (V : ℝ → Particle.Velocity) (t : ℝ) :=
  Spectral.ratio (Boost.rest (body a γ t) (lapse a.o t (γ t)) (V t))

def passages (a : Train) (γ : ℝ → ℝ) := {t | passage (body a γ t)}
def ends (a : Train) (γ : ℝ → ℝ) := {t | finish (body a γ t)}

theorem event_precision (ha : Controlled a C) (h : Path a.o γ δ)
    (hv : ∀ᶠ t in atTop, (V t).unit)
    (he : ∀ᶠ i in atTop, R i ∈ arc a i ∧ event (body a γ (R i))) :
    Latitude.Precise a (reading a γ V ∘ R) := by
  intro b hb
  obtain ⟨A,hA⟩ := Sharp.accuracy C h.margin (le_max_left 1 b)
    (max_lt one_lt_two hb)
  have ht := Passage.later (j := id) tendsto_id (he.mono fun _ hi => hi.1)
  filter_upwards [he,ht.eventually hv,ht.eventually h.away,(a.diverges.comp
    (tendsto_sub_atTop_nat 1)).eventually (eventually_ge_atTop A)] with i hi hu hh hl
  have hc := hA ⟨a,i,ha,R i,γ (R i),hi.1,hh⟩ hl hi.2 _ hu
  have hx := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hc
  have hy := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hx
  apply (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hy).trans
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right ..)
    (zero_le_two.trans (ha.late.sizes i).1)))

theorem passages_stream (ha : Controlled a C) (h : Path a.o γ δ)
    (hv : ∀ᶠ t in atTop, (V t).unit) :
    Stream a (hit a γ false) (passages a γ) (reading a γ V) := by
  refine ⟨inside a γ false,event_precision ha h hv ?_,?_⟩
  · exact (spans h ha).mono fun i hi => ⟨hi.negative.1,.inl hi.negative.2⟩
  filter_upwards [spans h ha] with i hi
  have hp : Sheets.present a i false := ⟨hi.late,by simp⟩
  exact ⟨(hi.interior hp).2,fun _ ht =>
    (hi.represents (b := false) ht).trans (and_iff_right hp)⟩

theorem order (ha : Controlled a C) (h : Path a.o γ δ) :
    ∀ᶠ i in atTop, ∀ t ∈ arc a i, t ∈ ends a γ ↔ 1/2 < a.r i ∧ t = hit a γ true i := by
  filter_upwards [spans h ha] with i hi t ht
  refine (hi.represents (b := true) ht).trans ?_
  simp [Sheets.present,hi.late]

theorem true_time (ha : Controlled a C) (h : Path a.o γ δ) :
    ∀ᶠ i in atTop, 1/2 < a.r i →
      peak a γ i < hit a γ false i ∧ hit a γ false i < hit a γ true i ∧
        hit a γ true i < peak a γ (i+1) := by
  filter_upwards [spans h ha,peaks ha h] with i hi hp hr
  refine ⟨hp.2.1,hi.earlier hi.negative (hi.positive hr),?_⟩
  exact (hi.interior (b := true) ⟨hi.late,fun _ => hr⟩).2.trans_le
    (arc_order (Nat.lt_succ_self i) (right_mem_Icc.mpr ((contains a i).1.trans (contains a i).2))
      (in_arc ..))

end
end Tidal.Transits
