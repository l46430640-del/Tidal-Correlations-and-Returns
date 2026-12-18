import Tidal.Science.Clock

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The threshold can be imposed separately on any two observers;
their starting points and velocities may vary with the threshold. -/

open Timing Duration

inductive Instrument | proper | curvature

variable {A C x y z τ ε L : ℝ} {D : Set ℝ} {Y : ℝ → ℝ}
variable {M g ρ : ℝ} {S : Set ℝ}

def bound (C g : ℝ) : Instrument → ℝ
  | .proper => B C g
  | .curvature => Cutoff.coefficient C

theorem bound_pos (hg : 0 < g) (C : ℝ) (r : Instrument) : 0 < bound C g r := by
  cases r
  · unfold bound B
    positivity
  exact Cutoff.coefficient_pos _

theorem levels : ∀ᶠ L in atTop, (0:ℝ) < L ∧ 1 < log L :=
  (eventually_gt_atTop 0).and (tendsto_log_atTop.eventually (eventually_gt_atTop 1))

namespace Logbook
variable (b : Logbook A C x)

def meter (τ : ℝ) : Instrument → Stream b.j
  | .proper => b.proper τ
  | .curvature => b.curvature τ

def before (τ L : ℝ) : Instrument → ℝ → Prop
  | .proper => fun t => τ/L < Duration.left b.a.o b.θ b.v t
  | .curvature => (· < Cutoff.cutoff b.a.o b.θ τ L)

def visible (τ L : ℝ) (r : Instrument) :=
  (Cutoff.times b.a b.θ (b.before τ L r) Tides.finish).ncard

def complete (τ L : ℝ) (r : Instrument) := b.visible τ L r - 1

def raw (τ L : ℝ) : ℝ :=
  (Cutoff.times b.a b.θ (b.before τ L .curvature) Tides.passage).ncard

theorem raw_eq (τ : ℝ) (hL : 1 < log L) : b.raw τ L = (b.curvature τ).countAt L := by
  exact congrArg Nat.cast (b.track.negatives b.record b.chain τ hL)

theorem visible_eq (r : Instrument) (hτ : 0 < τ) (hl : 0 < L) (hL : 1 < log L) :
    b.visible τ L r = (b.meter τ r).bitsAt L := by
  cases r
  · exact b.track.proper_count b.record b.chain b.geodesic hτ hl hL
  exact b.track.positives b.record b.chain τ hL

theorem reading_close (τ : ℝ) (r : Instrument) (hm : 0 ≤ M) (hx : Watch.Calm M x)
    (hb : r = .proper → b.start.G ≤ g) :
    Close (error A C (bound C g r) M τ) x (b.meter τ r).era := by
  cases r
  · exact b.proper_close τ hm hx (hb rfl)
  exact b.curvature_close τ hm hx

theorem ready (hτ : 0 < τ) (r : Instrument) (hg : 0 < g)
    (hr : Watch.Regular S) (hx : x ∈ S) (hm : 0 ≤ M) (hc : Watch.Calm M x)
    (hb : r = .proper → b.start.G ≤ g) (hl : 0 < L) (hL : 1 < log L)
    (hs : (M+error A C (bound C g r) M τ)*size 0 < sL L) :
    Stop (error A C (bound C g r) M τ) x (sL L) (b.complete τ L r) ∧
    b.complete τ L r + 1 = b.visible τ L r := by
  have he := b.reading_close τ r hm hc hb
  have ht := (b.meter τ r).era_top hr hx he
  have hp := error_pos (bound_pos hg C r) A C M τ
  have h₀ := (he.upper hp.le hm hc 0).trans_lt hs
  rw [complete,b.visible_eq r hτ hl hL]
  exact ⟨(b.meter τ r).stop ht he h₀,((b.meter τ r).entered ht h₀).symm⟩

end Logbook

def paired (b : Logbook A C x) (c : Logbook A C y) (τ L : ℝ) (r : Instrument) :=
  min (b.visible τ L r) (c.visible τ L r)

theorem Law.crossover (p : Law x Y D) (hρ : 0 < ρ) (hτ : 0 < τ) (r : Instrument)
    (b : ℝ → Logbook A C x) (c : ∀ L, Logbook A C (Y (amplitude ρ L))) (hg : 0 < g)
    (hb : ∀ᶠ L in allowed ρ D, r = .proper → (b L).start.G ≤ g ∧ (c L).start.G ≤ g) :
    Tendsto (fun L => ((b L).visible τ L r:ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)) ∧
    Tendsto (fun L => ((c L).visible τ L r:ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)) ∧
    (1 < ρ → ∀ᶠ L in allowed ρ D, ∀ i < paired (b L) (c L) τ L r,
      (b L).word i = (c L).word i) ∧
    Tendsto (fun L => unequal (b L) (c L) (paired (b L) (c L) τ L r))
      (allowed ρ D) (𝓝 (max (1-ρ) 0 / 2)) := by
  obtain ⟨S,hr,hx,hy⟩ := p.control
  obtain ⟨M,hm,hc⟩ := hr.increment
  let K := error A C (bound C g r) M τ
  have hK : 0 < K := error_pos (bound_pos hg C r) A C M τ
  let N := fun L => (b L).complete τ L r
  let P := fun L => (c L).complete τ L r
  have hh : ∀ᶠ L in allowed ρ D,
      (Stop K x (sL L) (N L) ∧ N L + 1 = (b L).visible τ L r) ∧
      (Stop K (Y (amplitude ρ L)) (sL L) (P L) ∧ P L + 1 = (c L).visible τ L r) := by
    filter_upwards [levels.filter_mono (show allowed ρ D ≤ atTop from inf_le_left),hb,
      (move hρ).eventually self_mem_nhdsWithin,
      restricted_top.eventually (eventually_gt_atTop ((M+K)*size 0))] with L hl hu he hs
    exact ⟨(b L).ready hτ r hg hr hx hm (hc _ hx) (fun h => (hu h).1) hl.1 hl.2 hs,
      (c L).ready hτ r hg hr (hy _ he) hm (hc _ (hy _ he)) (fun h => (hu h).2) hl.1 hl.2 hs⟩
  obtain ⟨hn,hp,ha,hd⟩ := Timing.cutoff hρ p.toShared hK.le
    (hh.mono fun _ h => h.1.1) (hh.mono fun _ h => h.2.1)
  have he : ∀ᶠ L in allowed ρ D, paired (b L) (c L) τ L r = pairedCount (N L) (P L) := by
    filter_upwards [hh] with L hl
    rw [paired,pairedCount,hl.1.2,hl.2.2]
  refine ⟨hn.congr' ?_,hp.congr' ?_,fun hu => ?_,hd.congr' ?_⟩
  · filter_upwards [hh] with L hl
    rw [hl.1.2]
  · filter_upwards [hh] with L hl
    rw [hl.2.2]
  · filter_upwards [ha hu,he] with L hi hl
    rw [hl,(b L).word_eq,(c L).word_eq]
    exact hi
  filter_upwards [he] with L hl
  rw [hl,unequal_eq]

end
end Tidal.Letter
