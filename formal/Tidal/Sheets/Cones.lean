import Tidal.Sheets.Slope
import Tidal.Sheets.Physical

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! Return to area time and the physical cones of the global metric.
Each graph descends to the angular circle. -/

open Causal (Window)
variable {g : Weaver.Metric} {a : Train} {j : ℕ} {δ β c C x A : ℝ} {b : Bool}

theorem periodic (a : Train) (j : ℕ) (b : Bool) : Function.Periodic (graph a j b) (2*π) := by
  intro y
  have he : face a j b (y+2*π) = face a j b y := by
    funext t
    simp [face,pose,tilt,spin,cone]
  rw [graph,graph,time,time,he]

theorem transverse (m : Window g a.o C β δ c) (h : Verified a j δ) (p : present a j b)
    (ht : A ∈ Icc (enters a j) (leaves a j)) (hx : Domain.Clear β δ (A,x))
    {v : Frame.Vector} (hd : Causal.Directed g (Weaver.radius (A,x)) v) (hv : 0 < v.o) :
    0 < Causal.radialSpeed a.o A * v.o - deriv (graph a j b) x * v.b := by
  have hy : δ < |sin x| := by
    have hl : 0 < δ := (reach_pos _).trans m.small
    have hz := le_abs_self (β*sin x)
    rw [abs_mul,m.sign,one_mul] at hz
    change 3*δ+reach A < β*sin x at hx
    linarith only [hx,hz,hl,reach_pos A]
  have hu := Causal.speed m.regular (Weaver.radius_pos _) hd
  rw [m.agrees ((launched a j).trans ht.1) hx] at hu
  have hp := (spacelike h p hy).2
  have hn := mul_pos (Causal.positive a.o A) hv
  rw [sub_pos]
  refine (le_abs_self _).trans_lt ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left hn hp)

def Surface (g : Weaver.Metric) (a : Train) (j : ℕ) (b : Bool) (β δ : ℝ) : Prop :=
  Function.Periodic (graph a j b) (2*π) ∧
  (∀ x, δ < |sin x| → ContDiffAt ℝ ∞ (graph a j b) x ∧ |deriv (graph a j b) x| < 1) ∧
  (∀ x y, 2*δ ≤ |sin x| → 2*δ ≤ |sin y| → x ≠ y →
    |graph a j b y-graph a j b x| < |y-x|) ∧
  (∀ A ∈ Icc (enters a j) (leaves a j), ∀ x, 3*δ < β*sin x →
    ∀ e, Gauge.Ortho e → Matrix.trace ((readout g e A x)^2) ≠ 0 ∧
      (cut b (special (readout g e A x)) ↔ light a.o A = graph a j b x)) ∧
  ∀ T θ s t, Trip a j g β δ T θ s t →
    ∀ E : ℝ × ℝ → Axis → Boost.Four, (∀ q, Gauge.Ortho (E q)) →
      ∃! q : ℝ × ℝ, q ∈ (fun i => (T i,θ i)) '' Icc s t ∧
        cut b (special (readout g (E q) q.1 q.2))

theorem surface (m : Window g a.o C β δ c) (h : Verified a j δ) (p : present a j b) :
    Surface g a j b β δ := by
  have ha : Sweep a j δ := ⟨h,⟨C,m.controlled⟩,m.small⟩
  refine ⟨periodic a j b,fun _ hx => spacelike h p hx,fun _ _ => ha.chord p,
    fun A ht x hx e he => ⟨(measure m h ht hx he).1,?_⟩,fun _ _ _ _ r => r.measured m h p⟩
  rw [identify m h ht hx he]
  have hz := le_abs_self (β*sin x)
  rw [abs_mul,m.sign,one_mul] at hz
  exact ha.read p ht (by linarith only [hx,hz,ha.pos])

end
end Tidal.Sheets
