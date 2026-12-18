import Tidal.Near.Lift

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

/-! The speciality index throughout both Kasner boxes, including
an arbitrary sequence of points within those boxes. -/

namespace Side

def pointAt (σ : Side) (a : Train) (j : ℕ) (θ u r : ℝ) :=
  eventAt (σ.chart a j 0 θ) u r

def prediction (σ : Side) (a : Train) (j : ℕ) := Ranks.Kasner (σ.target (Shadow.q a.r j))

def deviation (σ : Side) (a : Train) (j : ℕ) (θ u r : ℝ) :=
  ‖S (σ.pointAt a j θ u r) - σ.prediction a j‖

variable (σ : Side) {ι : Type} {u : Ultrafilter ι}
  {a : ι → Train} {j : ι → ℕ} {θ y r : ι → ℝ} {C δ M : ℝ}

theorem shape (hp : Tendsto (prev a j) u atTop) (hd : 0 < δ)
    (ha : ∀ᶠ i in u, δ ≤ |sin (θ i)|) (hw : ∀ᶠ i in u, Passage (a i) (j i) (θ i) C)
    (hb : 0 ≤ M) (hy : ∀ᶠ i in u, y i ∈ band M) (hr : ∀ᶠ i in u, r i ∈ band M) :
    (∀ᶠ i in u, quad (Tides.data (σ.pointAt (a i) (j i) (θ i) (y i) (r i))) ≠ 0) ∧
    Read (slow hp) (fun i => σ.deviation (a i) (j i) (θ i) (y i) (r i)) 0 := by
  let s := slow hp
  have h := hw.mono fun _ hi => hi.toControlled
  have e : Prior s a j C := ⟨h,by
    simpa only [one_mul] using! hp.eventually (Selection.log_dominated 2 1),slow_time hp⟩
  obtain ⟨x,m⟩ := (now e).base
  obtain ⟨_,_,_,_,_,p⟩ := central_window (now e) m
    (t := fun i => σ.center (a i) (j i)) (hw.mono fun _ w => (w.edge σ.cases_sign).1.window) θ
  have w := σ.match_ends hp hd ha hw (fun _ => 0)
  obtain ⟨n,D,v,q,hv⟩ := σ.sample w m p.rH h hb hy hr
  obtain ⟨hS,hq⟩ := q.invariant_read m.sweep
  rw [σ.special m.sweep hv] at hS
  have hv' := hS.sub (σ.kasner_read (m.shadow (now e)) m.sweep.ordered).cast
  rw [sub_self] at hv'
  exact ⟨hq,CRead.zero_iff.mp hv'⟩

end Side

structure Probe (C δ M : ℝ) where
  a : Train
  j : ℕ
  good : Controlled a C
  complete : 0 < j
  θ : ℝ
  angle : δ ≤ |sin θ|
  u : ℝ
  r : ℝ
  time : u ∈ band M
  space : r ∈ band M

namespace Probe
variable {C δ M : ℝ}

def prior (w : Probe C δ M) := w.a.T (w.j-1)
def point (w : Probe C δ M) (σ : Side) := σ.pointAt w.a w.j w.θ w.u w.r
def radius (w : Probe C δ M) := log w.prior^2
def late (C δ M : ℝ) := comap (prior (C := C) (δ := δ) (M := M)) atTop

theorem limit (C δ M : ℝ) : Tendsto (prev a j) (late C δ M) atTop :=
  tendsto_comap

theorem test (C : ℝ) (hd : 0 < δ) (hb : 0 ≤ M) (σ : Side)
    (u : Ultrafilter (Probe C δ M)) (hu : ↑u ≤ late C δ M) :
    (∀ᶠ w : Probe C δ M in u, quad (Tides.data (σ.pointAt w.a w.j w.θ w.u w.r)) ≠ 0) ∧
    Read (slow ((limit C δ M).mono_left hu))
      (fun w => σ.deviation w.a w.j w.θ w.u w.r) 0 := by
  have hp := (limit C δ M).mono_left hu
  have hw := passages (.of_forall Probe.good) (.of_forall Probe.complete)
    hp hd (.of_forall Probe.angle)
  exact σ.shape hp hd (.of_forall Probe.angle) hw hb (.of_forall Probe.time) (.of_forall Probe.space)

theorem threshold {P : Probe C δ M → Prop} (h : ∀ᶠ w in late C δ M, P w) :
    ∃ A, ∀ w : Probe C δ M, A ≤ w.prior → P w := by
  obtain ⟨s,hs,hh⟩ := h
  obtain ⟨A,hA⟩ := mem_atTop_sets.mp hs
  exact ⟨A,fun w hw => hh (show w.prior ∈ s from hA _ hw)⟩

theorem uniform_slow {ι : Type} {g f : ι → ℝ} {l : Filter ι} (ht : Tendsto g l atTop)
    (h : ∀ u : Ultrafilter ι, ∀ hu : ↑u ≤ l, Read (slow (ht.mono_left hu)) f 0) :
    ∃ b > (0:ℝ), ∀ᶠ i in l, |f i| ≤ exp (-(b*log (g i)^2)) :=
  uniform (f := f) ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_log_atTop.comp ht)) h

theorem uniform_bound (C : ℝ) (hd : 0 < δ) (hb : 0 ≤ M) (σ : Side) :
    ∃ b > (0:ℝ), ∀ᶠ w in late C δ M,
      |σ.deviation w.a w.j w.θ w.u w.r| ≤ exp (-(b*w.radius)) := by
  have h := uniform_slow (limit C δ M)
    (f := fun w : Probe C δ M => σ.deviation w.a w.j w.θ w.u w.r)
    (fun u hu => (test C hd hb σ u hu).2)
  simpa only [radius,prior,prev] using h

theorem shape (C : ℝ) (hd : 0 < δ) (hb : 0 ≤ M) (σ : Side) :
    ∃ b > (0:ℝ), ∃ A, ∀ w : Probe C δ M, A ≤ w.prior →
      quad (Tides.data (σ.pointAt w.a w.j w.θ w.u w.r)) ≠ 0 ∧
        σ.deviation w.a w.j w.θ w.u w.r ≤ exp (-(b*w.radius)) := by
  have hr : ∀ᶠ w in late C δ M, quad (Tides.data (σ.pointAt w.a w.j w.θ w.u w.r)) ≠ 0 :=
    ultra fun u hu => (test C hd hb σ u hu).1
  obtain ⟨b,hb',he⟩ := uniform_bound C hd hb σ
  refine ⟨b,hb',Probe.threshold (C := C) (δ := δ) (M := M) ?_⟩
  filter_upwards [hr,he] with w hm hf
  exact ⟨hm,(abs_le.mp hf).2⟩

end Probe

end
end Tidal.Zoom
