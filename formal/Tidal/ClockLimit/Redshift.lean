import Tidal.ClockLimit.Box

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open Particle Tidal.Frame
abbrev Three := ℝ × ℝ × ℝ
variable {Z : Set Fields} {v : Velocity}

def direction (v : Velocity) : Three := (v.x/v.G,v.y/v.G,v.b/v.G)

def block (M : ℝ) : Set Three :=
  Icc (-M) M ×ˢ Icc (-M) M ×ˢ Icc (-M) M

theorem block_compact (M : ℝ) : IsCompact (block M) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem cube (hv : v.unit) : direction v ∈ block 1 := by
  have h (u : ℝ) (hu : |u| < v.G) : u/v.G ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc,← abs_le,abs_div,abs_of_pos hv.1,div_le_one hv.1]
    exact hu.le
  obtain ⟨_,hx,hy,hb⟩ := Velocity.spatial hv
  exact ⟨h _ hx,h _ hy,h _ hb⟩

def shift (z : Fields × Three) :=
  acceleration (frame z.1) ⟨1,z.2.1,z.2.2.1,z.2.2.2⟩ Axis.O

theorem shift_continuous : Continuous shift := by
  unfold shift
  simp only [acceleration,contract,Velocity.atAxis,gamma,frame,Vacuum.form,tr,Reduced.six]
  fun_prop

theorem shift_eq (hv : v.unit) (p : Fields) :
    shift (p,direction v) = acceleration (frame p) v Axis.O/v.G/v.G := by
  have hh := hv.1
  simp [shift,acceleration,contract,Velocity.atAxis,gamma,direction]
  field_simp

structure Controls (K : ℝ) (Z : Set Fields) (L : ℝ) : Prop where
  pos : 0 < L
  slow : ∀ p ∈ Z, lapse K p ≤ L
  change : ∀ p ∈ Z, ∀ u : Velocity, u.unit → -L ≤ acceleration (frame p) u Axis.O/u.G/u.G

theorem controls (K : ℝ) (hz : IsCompact Z) : ∃ L, Controls K Z L := by
  obtain ⟨C,hc⟩ := hz.exists_bound_of_continuousOn (lapse_continuous K).continuousOn
  obtain ⟨D,hd⟩ := (hz.prod (block_compact 1)).exists_bound_of_continuousOn shift_continuous.continuousOn
  refine ⟨max 1 (max C D),lt_of_lt_of_le one_pos (le_max_left ..),?_,?_⟩
  · exact fun p hp => (le_abs_self _).trans ((hc p hp).trans
      ((le_max_left _ D).trans (le_max_right ..)))
  intro p hp u hu
  rw [← shift_eq hu]
  exact (abs_le.mp ((hd (p,direction u) ⟨hp,cube hu⟩).trans
    ((le_max_right C _).trans (le_max_right ..)))).1

end
end Tidal.ClockLimit
