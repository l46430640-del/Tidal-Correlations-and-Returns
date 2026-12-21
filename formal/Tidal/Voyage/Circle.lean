import Tidal.Voyage.Arrival

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Voyage
noncomputable section
open scoped NNReal

open Real Pilot Quadrature Reduced Landing Horizon
open scoped ContDiff ENat
variable {o : Turn.Orbit} {m : Charge} {g G : World} {κ c θ P A B x y s t u E M : ℝ}
  {γ : ℝ → Plane} {R : ℝ → ℝ} {p : Plane}
variable {U : Set ℝ} {D : ℝ} {L : Set Plane} {η : Plane → ℝ}

theorem represent (hp : 0 < P) (x : ℝ) :
    ∃ n : ℤ, x+n • P ∈ Ico (0:ℝ) P := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hp x 0
  exact ⟨-n,by simpa [sub_eq_add_neg] using hn⟩

def representative (hp : 0 < P) (x : ℝ) :=
  x+(represent hp x).choose • P

theorem represented (hp : 0 < P) (x : ℝ) :
    representative hp x ∈ Ico 0 P ∧ ∃ n : ℤ, representative hp x = x+n • P :=
  ⟨(represent hp x).choose_spec,_,rfl⟩

def label (h : Solution P g) (hp : 0 < P) (hm : 0 < m.twist) (A : ℝ) (p : Plane) :=
  representative hp (position (track h hp hm A p))

def range (P B : ℝ) := {p ∈ Pilot.cell P 0 | |p 1| ≤ B}

theorem in_cell (hp : p ∈ Pilot.cell P 0) : p 0 ∈ Ico 0 P := by
  simpa [Pilot.cell] using hp

def Density (P B D : ℝ) (η : Plane → ℝ) :=
  ∀ U : Set ℝ, volume {p ∈ range P B | η p ∈ U} ≤ volume U * ENNReal.ofReal (2*D)

theorem density (h : Radial o κ c θ P g) (hl : Impulse.Limit o κ c M) (hm : Impulse.Fixed m M)
    (hr : Remaining R (rays g)) (B : ℝ) :
    Density P B (Impulse.box M B)
      (label h.toSolution (period_pos h.freq) hm.twist (clock o κ o.a)) := by
  intro U
  have hp := period_pos h.freq
  have he := (lift h hl hm hr).missed hp (J := U) (S := range P B)
    (B := Impulse.box M B) (fun _ hx => bound h hl hm hx.2.1.2)
  apply le_trans (measure_mono _) he
  exact fun _ hx => ⟨hx.1.1,hx.1,_,hx.2⟩

theorem shift_to (h : Radial o κ c θ P g) (hm : 0 < m.twist)
    (hr : Remaining R (rays g)) (ht : clock o κ o.a ≤ t) (p : Plane) :
    ∃ n : ℤ, |track h.toSolution (period_pos h.freq) hm (clock o κ o.a) p t 0+n • P -
      label h.toSolution (period_pos h.freq) hm (clock o κ o.a) p| ≤ R t := by
  obtain ⟨_,n,he⟩ := represented (period_pos h.freq)
    (position (track h.toSolution (period_pos h.freq) hm (clock o κ o.a) p))
  refine ⟨n,?_⟩
  rw [label,he,add_sub_add_right_eq_sub]
  exact (destination h hm hr (follows h.toSolution _ hm _ p)).2 _ ht

end
end Tidal.Voyage
