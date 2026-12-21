import Tidal.Landing.Entrance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse Generic
variable {a b : Train} {o : Orbit} {t C r z v : ℝ} {j : ℕ → ℕ}
/-- Restore the initial slice of the given orbit after selecting
a typical tail. Only the labels of the zero times change. -/
structure Original (o : Orbit) (a b : Train) (t : ℝ) : Prop where
  later : Later o a.o t
  same : b.o = o
  times : ∀ i, b.z i = a.z i + t

theorem restore (h : Later o a.o t) : ∃ b, Original o a b t := by
  have h0 (i) := h.start.ge.trans (a.starts i)
  have hs {u} (hu : 0 ≤ u) : a.o.s u = o.s (u+t) :=
    congrFun (h.translate hu) 1
  have hp (i) : a.o.p (a.z i) = o.p (a.z i+t) := congrFun (h.translate (h0 i)) 2
  have hz (i) : o.s (a.z i+t) = 0 := (hs (h0 i)).symm.trans (a.chain i).left
  have hc (i) : o.Crossing (a.z i+t) (a.z (i+1)+t) := by
    refine ⟨h.zero.le.trans (add_nonneg (h0 i) h.time),by gcongr; exact (a.chain i).ordered,
      hz i,hz _,?_⟩
    intro u hu
    have hx : u-t ∈ Ioo (a.z i) (a.z (i+1)) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have he := (a.chain i).inside (u-t) hx
    rw [hp i,hs ((h0 i).trans hx.1.le),sub_add_cancel] at he
    exact he
  exact ⟨⟨o,fun i => a.z i+t,hc⟩,h,rfl,fun _ => rfl⟩

namespace Original
variable (h : Original o a b t)
include h

theorem translate {u : ℝ} (hu : 0 ≤ u) : State.chart b.o (u+t) = State.chart a.o u := by
  rw [h.same,h.later.translate hu]

theorem preserve : b.T = a.T ∧ b.H = a.H ∧ b.v = a.v ∧ b.r = a.r := by
  have he (i) : State.chart b.o (b.z i) = State.chart a.o (a.z i) := by
    rw [h.times]; exact h.translate (h.later.start.ge.trans (a.starts i))
  have ht : b.T = a.T := funext fun i => congrFun (he i) 0
  have hh : b.H = a.H := by
    funext i
    rw [Train.H,Train.H,← Flux.chart_h (b.starts _),← Flux.chart_h (a.starts _),he]
  have hv : b.v = a.v := funext fun i => congrArg abs (congrFun (he i) 2)
  exact ⟨ht,hh,hv,by unfold Train.r; rw [hh,hv]⟩

theorem chain (e : Timing.Chain a z j C) : Timing.Chain b z j C := by
  obtain ⟨ht,hh,hv,hr⟩ := h.preserve
  constructor
  · exact ⟨e.initial,by rw [hr]; exact e.before,by rw [hr]; exact e.right,
      by rw [hr]; exact e.inside,e.lengths,by rw [hr]; exact e.rank,by rw [hr]; exact e.bits⟩
  · exact e.increasing
  · constructor
    · constructor
      · rw [ht,hh]; exact e.late.energy
      · rw [hv,ht]; exact e.late.speed
      · rw [hr,ht]; exact e.late.gap
      intro u hu
      rw [h.times] at hu
      have hp : a.z 0 ≤ u-t := by linarith
      have hx := h.translate ((h.later.start.ge.trans (a.starts _)).trans hp)
      rw [sub_add_cancel] at hx
      rw [← Flux.chart_h ((b.starts 0).trans (by rw [h.times]; exact hu)),
        ← Flux.chart_n ((b.starts 0).trans (by rw [h.times]; exact hu))]
      change 8*State.h (State.chart b.o u) ≤ State.chart b.o u 0 * State.n (State.chart b.o u)
      rw [hx,Flux.chart_h ((a.starts _).trans hp),Flux.chart_n ((a.starts _).trans hp)]
      exact e.late.lapse _ hp
    · exact e.late.rate
    · rw [ht]; exact e.late.large
  intro u hu
  rw [h.times] at hu
  have hp : a.z 0 ≤ u-t := by linarith
  have hx := h.translate ((h.later.start.ge.trans (a.starts _)).trans hp)
  rw [sub_add_cancel] at hx
  rw [hx]; exact e.rough _ hp

end Original

theorem train (h : Survey o C) :
    ∃ a : Train, a.o = o ∧ ∃ z v j, Paired z v ∧ Timing.Chain a z j C := by
  obtain ⟨t,u,σ,l,a,_,_,g⟩ := checkpoint h.returns one_pos 0
  obtain ⟨v,hv⟩ := g.law.exists_pair
  obtain ⟨j,hj⟩ := Timing.chain g.family g.member g.launch
  obtain ⟨b,hb⟩ := restore (g.later h.zero rfl)
  exact ⟨b,hb.same,_,v,_,hv.joint.joint,hb.chain hj⟩

theorem visits (h : Survey o C) (hp : 0 < r) (hr : r < 1/4) :
    ∃ (a : Train) (j : ℕ → ℕ), a.o = o ∧ Series a (fun l => j l+1) (4*C) r ∧
      (∀ l, 1/2 < a.r (j l)) ∧ ∀ t, a.z 0 ≤ t → Flux.Rough C (State.chart o t) := by
  obtain ⟨a,ha,z,v,j,hz,he⟩ := train h
  obtain ⟨k,hk⟩ := entrance he hz hp hr
  exact ⟨a,fun l => j (k l),ha,hk,fun _ => he.right _,by rw [← ha]; exact he.rough⟩

end
end Tidal.Landing
