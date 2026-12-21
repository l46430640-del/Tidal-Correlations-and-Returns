import Tidal.Track.One

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Track
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α : Type*} {s : Scale α} {δ G : ℝ} {A g f : α → ℝ} {k m : ℕ}
open Soliton Singular
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {R : Submodule ℝ X}
  {e : X} {p : Parameters α X} {i : Bool} {u : α → X → ℂ} {j : α}

/-- Conditions carried from one pair of incoming lines to the next.
No lower bound on the next active slope enters this invariant. -/
structure Aligned (s : Scale α) (R : Submodule ℝ X) (A g f : α → ℝ) (k : ℕ)
    (δ : ℝ) (i : Bool) (p : Parameters α X) : Prop where
  r : Datum s R p.r
  n : Datum s R p.n
  o : Datum s R p.o
  H : Datum s R p.H
  d : Datum s R p.d
  pos : ∀ᶠ j in s.l, 0 < (p.n j 0).re
  na : Away s (fun j => p.n j 0)
  rate : ∀ᶠ j in s.l, (p.r j 0).re = speed g k j
  intercept : ∀ ε > 0, ∀ᶠ j in s.l, |(p.H j 0).re - anchor A g f j| ≤ ε * A j
  neg : ∀ᶠ j in s.l, (p.line i (j,date A g f k j) 0).re ≤ -δ * A j

def translate (p : Parameters α X) (u : α → X → ℂ) : Parameters α X :=
  {p with d := fun j x => p.d j x + u j x}

namespace Aligned
variable (q : Aligned s R A g f k δ i p) (h : Timing s A g f m δ G)
include q

theorem adjust (hu : Datum s R u) (hz : ∀ᶠ j in s.l, u j 0 = 0) :
    Aligned s R A g f k δ i (translate p u) := by
  refine ⟨q.r,q.n,q.o,q.H,q.d.add hu,q.pos,q.na,q.rate,q.intercept,?_⟩
  filter_upwards [q.neg,hz] with j hj he
  simpa [Parameters.line,Parameters.drift,translate,he] using hj

theorem drift : Datum s R (p.drift i) := by
  have hi := Datum.const (s := s) (R := R) (c := Leg.flag i) (by cases i <;> simp [Leg.flag])
  exact (Datum.const (c := 1) rfl).sub (((q.r.add hi).power 2).scale (c := 4) (by simp))

include h

theorem away (hk : k ≤ m) : Away s (fun j => p.r j 0) := by
  apply (Away.const s (d := (1:ℂ)) one_ne_zero).mono
  filter_upwards [q.rate,h.terminal hk] with j hj hr
  rw [norm_one]
  exact le_trans (by linarith [h.pos,hr.1]) (Complex.re_le_norm (p.r j 0))

theorem good (hk : k < m) (hj : Datum s R p.j) (ha : Away s (fun j => p.j j 0)) :
    Good s R p :=
  ⟨q.r,q.n,hj,q.o,q.H,q.d,q.pos,q.na,q.away h hk.le,ha⟩

theorem one (hk : k < m) (hg : Good s R p) :
    ∀ᶠ j in s.l, One δ G A g f k p j := by
  have hp := buffer_pos h.pos G
  filter_upwards [h.inside hk.le,h.inside hk,h.rate hk,q.intercept _ hp,hg.offset h.late hp,
    q.rate,q.r.center] with j h₁ h₂ hr hh hl he hi
  rw [speed_succ] at h₂
  exact ⟨⟨h₁,h₂,hr.1,h.pos,hh,hl⟩,he,hi⟩

theorem step (hk : k < m) (hg : Good s R p) (u : α → X → ℂ) :
    Aligned s R A g f (k+1) δ (!i) (p.step i u) := by
  have hi := Datum.const (s := s) (R := R) (c := Leg.flag i) (by cases i <;> simp [Leg.flag])
  refine ⟨q.r.sub (.const rfl),q.n,hg.j,
    q.H.sub ((Datum.const (c := 2) (by simp)).mul hg.ell),
    q.d.sub (hi.mul (q.H.sub hg.ell)),q.pos,q.na,?_,?_,?_⟩
  · filter_upwards [q.rate] with j hj
    simp [Parameters.step,speed_succ,hj]
  · intro ε hε
    filter_upwards [q.intercept _ (half_pos hε),hg.offset h.late
      (show 0 < ε/4 by positivity)] with j hj he
    simp only [Parameters.step,Complex.sub_re,Complex.mul_re,Complex.re_ofNat,
      Complex.im_ofNat,zero_mul,sub_zero,abs_le]
    rw [abs_le] at hj he
    constructor <;> linarith
  · filter_upwards [q.one h hk hg,q.neg,h.order hk] with j hj hd ht
    exact hj.next_d hd ht u

theorem reflection (hk : k < m) (hg : Good s R p) :
    Reflection (h.band hk) R i p (date A g f k) (date A g f (k+1)) (margin δ G) := by
  have hp := margin_pos h.pos G
  have hw := h.window hk
  have ho := q.one h hk hg
  refine ⟨hw,hg,?_,⟨(h.order hk).mono fun _ he => left_mem_Icc.mpr he,hp,?_⟩,
    ⟨hw.mem,hp,?_⟩⟩
  · apply during.mpr
    filter_upwards [ho,q.neg] with j hj hn t ht
    have h₁ := hj.inactive ht
    have h₂ := hj.bound i ht.1
    have h₃ := hj.corridor.decays ht hn
    exact ⟨h₁.1,h₁.2,h₂.1.trans h₃,h₂.2.trans h₃⟩
  · exact ho.mono fun _ hj => hj.before
  · exact ho.mono fun _ hj => hj.after

end Aligned

end
end Tidal.Track
