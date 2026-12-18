import Tidal.Timing.Cutoff
import Tidal.Trim.Single

open Set Filter Topology Real
namespace Tidal.Timing
noncomputable section
open BianchiIX MeasureTheory Turn Shadow Selection Entropy Watch
open scoped ENNReal Classical

/-! Each level attached to an event is the largest level attained
up to that event. A level need not increase strictly, and the
initial partial pulse can contribute either zero or one passage. -/

open Crossover

def index (f : ℕ → ℝ) (s : ℝ) := sInf {i : ℕ | s ≤ f i}

theorem before {f : ℕ → ℝ} {s : ℝ} {i : ℕ} (h : i < index f s) : f i < s :=
  lt_of_not_ge fun he => h.not_ge (Nat.sInf_le he)

theorem reached {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (s : ℝ) : s ≤ f (index f s) :=
  Nat.sInf_mem (show {i : ℕ | s ≤ f i}.Nonempty from
    (hf.eventually (eventually_ge_atTop s)).exists)

theorem index_iff {f : ℕ → ℝ} (hm : Monotone f) (hf : Tendsto f atTop atTop)
    {s : ℝ} {i : ℕ} : i < index f s ↔ f i < s :=
  ⟨before,fun h => lt_of_not_ge fun he => h.not_ge ((reached hf s).trans (hm he))⟩

theorem index_range {f : ℕ → ℝ} (hm : Monotone f) (hf : Tendsto f atTop atTop)
    (s : ℝ) : (Finset.range (index f s) : Set ℕ) = {i | f i < s} := by
  ext i
  exact (Finset.mem_range.trans (index_iff hm hf))

structure Stream (j : ℕ → ℕ) where
  era : ℕ → ℝ
  passage : ℕ → ℝ
  missed : ℕ
  partialPulse : missed ≤ 1
  bits : Monotone era
  pulses : Monotone passage
  left : ∀ k, passage (j k) ≤ era k
  right : ∀ k, era k ≤ passage (j k+1)

namespace Stream
variable {j : ℕ → ℕ} (w : Stream j) {K x M C : ℝ} {a : Train} {S : Set ℝ}

def observed (s : ℝ) := index w.era s
def complete (s : ℝ) := w.observed s - 1
def total (s : ℝ) := index w.passage s - w.missed

theorem era_top (hr : Watch.Regular S) (hx : x ∈ S) (hc : Close K x w.era) :
    Tendsto w.era atTop atTop := by
  have hh := limit (Z := fun _ => x) (N := id) (A := w.era) hr (Eventually.of_forall fun _ => hx)
    tendsto_id (Eventually.of_forall hc)
  apply (hh.pos_mul_atTop hpos tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)

theorem passage_top (he : Tendsto w.era atTop atTop) : Tendsto w.passage atTop atTop := by
  refine tendsto_atTop.mpr fun s => ?_
  obtain ⟨n,hn⟩ := (he.eventually (eventually_ge_atTop s)).exists
  filter_upwards [eventually_ge_atTop (j n+1)] with i hi
  exact (hn.trans (w.right n)).trans (w.pulses hi)

theorem entered (he : Tendsto w.era atTop atTop) {s : ℝ} (hs : w.era 0 < s) :
    w.observed s = w.complete s + 1 :=
  (Nat.sub_add_cancel ((index_iff w.bits he).mpr hs)).symm

theorem stop (he : Tendsto w.era atTop atTop) (hc : Close K x w.era)
    {s : ℝ} (hs : w.era 0 < s) : Stop K x s (w.complete s) := by
  apply hc.stop
  · exact (before (f := w.era) (s := s) (i := w.complete s)
      (by change _ < w.observed s; rw [w.entered he hs]; omega)).le
  rw [← w.entered he hs]
  exact reached he _

theorem sandwich (he : Tendsto w.era atTop atTop) {s : ℝ} (hs : w.era 0 < s) :
    j (w.complete s) ≤ w.total s ∧ w.total s ≤ j (w.complete s+1)+1 := by
  have hl := (w.left (w.complete s)).trans_lt (before (f := w.era) (s := s)
    (by change _ < w.observed s; rw [w.entered he hs]; omega))
  have h1 := (index_iff w.pulses (w.passage_top he)).mpr hl
  have hu : s ≤ w.era (w.complete s+1) := by rw [← w.entered he hs]; exact reached he _
  have h2 : index w.passage s ≤ j (w.complete s+1)+1 :=
    Nat.sInf_le (hu.trans (w.right _))
  have := w.partialPulse
  unfold total
  omega

theorem counts (h : Chain a x j C) (hr : Watch.Regular S) (hx : x ∈ S) (hk : 0 ≤ K)
    (hc : Close K x w.era) : Trim.Rate w.complete ∧ Trim.Counts x (fun s => w.total s) := by
  have ht := w.era_top hr hx hc
  have hn : Trim.Rate w.complete := proportion hr (Z := fun _ => x)
    (Eventually.of_forall fun _ => hx) hk tendsto_id
      ((eventually_gt_atTop (w.era 0)).mono fun _ hs => w.stop ht hc hs)
  refine ⟨hn,w.complete,3,hn,?_⟩
  filter_upwards [eventually_gt_atTop (w.era 0)] with s hs
  have he (n : ℕ) : (j n:ℝ) = 2 + Trim.raw x n := by
    rw [h.code_sum]
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum,Trim.raw]
  obtain ⟨h1,h2⟩ := w.sandwich ht hs
  have h3 := Nat.cast_le (α := ℝ) |>.mpr h1
  have h4 := Nat.cast_le (α := ℝ) |>.mpr h2
  rw [he] at h3
  rw [Nat.cast_add,Nat.cast_one,he] at h4
  constructor <;> linarith

end Stream

end
end Tidal.Timing
