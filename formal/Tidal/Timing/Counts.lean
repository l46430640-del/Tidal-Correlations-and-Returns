import Tidal.Timing.Stream

open Set Filter Topology Real
namespace Tidal.Timing
noncomputable section
open BianchiIX MeasureTheory Turn Shadow Selection Entropy Watch
open scoped ENNReal Classical

/-! Compare all passages and all bits at the same external level.
The observation thresholds on the two sides may be unrelated. -/

open Crossover

variable {x y ρ C K : ℝ} {S D : Set ℝ} {Y : ℝ → ℝ}
  {j k : ℕ → ℕ} {a b : Train}

namespace Stream

def countAt (w : Stream j) (L : ℝ) := (w.total (sL L):ℝ)
def bitsAt (w : Stream j) (L : ℝ) := w.observed (sL L)

theorem lift_often {P : ℝ → Prop} (hp : ∃ᶠ s in atTop, P s) :
    ∃ᶠ L in atTop, P (sL L) := by
  apply (tendsto_exp_atTop.comp tendsto_exp_atTop).frequently
  simpa [sL]

structure Comparison (w : Stream j) (v : Stream k) : Prop where
  minimum : Tendsto (fun L => min (w.countAt L) (v.countAt L)/Trim.scale (sL L))
    atTop (𝓝 Trim.strength)
  positive : ∀ᶠ L in atTop, 0 < w.countAt L ∧ 0 < v.countAt L
  high : ∀ R : ℝ, ∃ᶠ L in atTop, R < w.countAt L/v.countAt L
  low : ∀ r : ℝ, 0 < r → ∃ᶠ L in atTop, 0 < w.countAt L/v.countAt L ∧ w.countAt L/v.countAt L < r

theorem compared (w : Stream j) (v : Stream k) (ha : Chain a x j C) (hb : Chain b y k C)
    (hr : Watch.Regular S) (hx : x ∈ S) (hy : y ∈ S) (hk : 0 ≤ K)
    (hw : Close K x w.era) (hv : Close K y v.era) (hp : Trim.Law (x,y)) :
    Comparison w v ∧
      (∀ R : ℝ, ∃ᶠ L in atTop, ∃ i < w.complete (sL L), R * v.countAt L < digit x i) ∧
      (∀ R : ℝ, ∃ᶠ L in atTop, ∃ i < v.complete (sL L), R * w.countAt L < digit y i) := by
  obtain ⟨hw1,hw2⟩ := w.counts ha hr hx hk hw
  obtain ⟨hv1,hv2⟩ := v.counts hb hr hy hk hv
  obtain ⟨hh,hl⟩ := hp.ratios hw2 hv2
  exact ⟨⟨(hp.minimum hw2 hv2).comp scale_top,scale_top.eventually (hp.positive hw2 hv2),
      fun R => lift_often (hh R),fun r hr => lift_often (hl r hr)⟩,
    fun R => lift_often (hp.one_era hw1 hv2 R),fun R => lift_often (hp.symm.one_era hv1 hw2 R)⟩

variable {J : ℝ → ℕ → ℕ}

def commonBits (w : Stream j) (v : (ε : ℝ) → Stream (J ε)) (ρ L : ℝ) :=
  min (w.bitsAt L) ((v (amplitude ρ L)).bitsAt L)

theorem crossover (w : Stream j) (v : (ε : ℝ) → Stream (J ε))
    (hρ : 0 < ρ) (ht : Shared x Y D) (hk : 0 ≤ K)
    (hw : Close K x w.era) (hv : ∀ ε ∈ D, Close K (Y ε) (v ε).era) :
    Tendsto (fun L => (w.bitsAt L:ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)) ∧
    Tendsto (fun L => ((v (amplitude ρ L)).bitsAt L:ℝ)/sL L)
      (allowed ρ D) (𝓝 (1/h)) ∧
    (1 < ρ → ∀ᶠ L in allowed ρ D, Bits x (Y (amplitude ρ L)) (w.commonBits v ρ L)) ∧
    Tendsto (fun L => fraction x (Y (amplitude ρ L)) (w.commonBits v ρ L))
      (allowed ρ D) (𝓝 (max (1-ρ) 0 / 2)) := by
  obtain ⟨S,hr,hx,hy⟩ := ht.control
  obtain ⟨M,hm,hc⟩ := hr.increment
  let N := fun L => w.complete (sL L)
  let P := fun L => (v (amplitude ρ L)).complete (sL L)
  have h1 : ∀ᶠ L in allowed ρ D, Stop K x (sL L) (N L) ∧ w.bitsAt L = N L+1 := by
    have hu := w.era_top hr hx hw
    filter_upwards [restricted_top.eventually (eventually_gt_atTop (w.era 0))] with L hl
    exact ⟨w.stop hu hw hl,w.entered hu hl⟩
  have h2 : ∀ᶠ L in allowed ρ D, Stop K (Y (amplitude ρ L)) (sL L) (P L) ∧
      (v (amplitude ρ L)).bitsAt L = P L+1 := by
    filter_upwards [(move hρ).eventually self_mem_nhdsWithin,
      restricted_top.eventually (eventually_gt_atTop ((M+K)*size 0))] with L he hl
    have hf := hv _ he
    have hu := (v _).era_top hr (hy _ he) hf
    have hz := (hf.upper hk hm (hc _ (hy _ he)) 0).trans_lt hl
    exact ⟨(v _).stop hu hf hz,(v _).entered hu hz⟩
  obtain ⟨hx',hy',hi,hd⟩ := cutoff hρ ht hk (h1.mono fun _ h => h.1) (h2.mono fun _ h => h.1)
  have hb : ∀ᶠ L in allowed ρ D, pairedCount (N L) (P L) = w.commonBits v ρ L := by
    filter_upwards [h1,h2] with L hu hv
    rw [commonBits,hu.2,hv.2,pairedCount]
  refine ⟨hx'.congr' ?_,hy'.congr' ?_,fun hp => ?_,hd.congr' ?_⟩
  · filter_upwards [h1] with L hl
    rw [hl.2]
  · filter_upwards [h2] with L hl
    rw [hl.2]
  · filter_upwards [hi hp,hb] with L h h' using h' ▸ h
  filter_upwards [hb] with L hl
  rw [hl]

theorem pushes {f g : ℕ → ℝ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (he : ∀ᶠ i in atTop, f i ≤ g (i+1)) :
    ∀ᶠ L in atTop, index g (sL L) ≤ index f (sL L)+1 := by
  obtain ⟨i,hi⟩ := eventually_atTop.mp he
  filter_upwards [scale_top.eventually (eventually_gt_atTop (f i))] with L hl
  exact Nat.sInf_le ((reached ht (sL L)).trans (hi _ ((index_iff hf ht).mpr hl).le))

theorem same_solution (w v : Stream j) (hw : Tendsto w.era atTop atTop)
    (hv : Tendsto v.era atTop atTop)
    (hl : ∀ᶠ i in atTop, w.passage i ≤ v.passage (i+1))
    (hr : ∀ᶠ i in atTop, v.passage i ≤ w.passage (i+1)) :
    ∀ᶠ L in atTop, |w.countAt L - v.countAt L| ≤ 2 := by
  have hf := w.passage_top hw
  have hg := v.passage_top hv
  filter_upwards [pushes w.pulses hf hl,pushes v.pulses hg hr] with L h1 h2
  have := w.partialPulse
  have := v.partialPulse
  have hu : w.total (sL L) ≤ v.total (sL L)+2 := by unfold total; omega
  have hl : v.total (sL L) ≤ w.total (sL L)+2 := by unfold total; omega
  rw [countAt,countAt,abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add'] <;> exact_mod_cast (by first | exact hu | exact hl)

end Stream

end
end Tidal.Timing
