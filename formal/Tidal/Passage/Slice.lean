import Tidal.Surge.Wall
import Tidal.Surge.Magnetic
import Tidal.Surge.Lifetime
import Tidal.Near.Peak

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

/-- Window sizes and parameters do not require an almost-everywhere hypothesis. -/
def err (a : Train) (i : ℕ) := small a i^2
def Q (a : Train) (i : ℕ) := 1/a.r i
def k (a : Train) (i : ℕ) := a.v i/(2*a.H i)
def ratio (a : Train) (i : ℕ) := a.H i/a.v i

theorem err_pos (a : Train) (i : ℕ) : 0 < err a i := sq_pos_of_pos (exp_pos _)
theorem vanishing (a : Train) : Tendsto (err a) atTop (𝓝 0) := by
  simpa using! (small_limit a).pow 2
theorem high (a : Train) (i : ℕ) : 1 < Q a i := (Zoom.sweep a i).ordered
theorem kpos (a : Train) (i : ℕ) : 0 < k a i := (Zoom.sweep a i).radius
theorem half (a : Train) (i : ℕ) : k a i < 1/2 := by
  have h : 0 < 1-2*k a i := (Zoom.sweep a i).small
  linarith
theorem one (a : Train) (i : ℕ) : 1 < ratio a i := (one_lt_div (a.vpos _)).mpr (a.vlt _)
theorem sum (a : Train) (i : ℕ) : Q a i + 1/Q a i = 2*ratio a i := by
  have hv := a.vpos i
  have hp : 0 < a.r i := (phase_eq hv (a.vlt i)).1
  have he : 2*a.H i*a.r i = a.v i*(1+a.r i^2) := (phase_eq hv (a.vlt i)).2.2
  unfold Q ratio
  field_simp
  linarith only [he]

structure Band (a : Train) (i : ℕ) : Prop where
  start : 0 < i
  wide : 0 < width a i
  late : err a i ≤ 1/8

theorem bands (a : Train) : ∀ᶠ i in atTop, Band a i := by
  filter_upwards [eventually_gt_atTop 0,(tall a).eventually (eventually_gt_atTop 0),
    (vanishing a).eventually_le_const (by norm_num : (0:ℝ) < 1/8)] with i h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

structure Site (a : Train) (i : ℕ) (t : ℝ) : Prop extends Band a i where
  arc : t ∈ Pulse.arc a i
  size : |a.o.s t| ≤ width a i

theorem later {ι : Type} {l : Filter ι} {j : ι → ℕ} {f : ι → ℝ} (hj : Tendsto j l atTop)
    (hf : ∀ᶠ m in l, f m ∈ arc a (j m)) : Tendsto f l atTop :=
  tendsto_atTop_mono' _ (hf.mono fun _ h => (arc_slot h).1)
    ((Orbit.sequence_atTop a.chain).comp ((tendsto_sub_atTop_nat 1).comp hj))

namespace Site
variable (h : Site a i t)
include h

theorem active : a.o.a ≤ t := Pulse.active h.arc
theorem nz : a.o.p t ≠ 0 := nonzero h.wide h.arc h.size
theorem sign : dir a i*a.o.p t = |a.o.p t| := oriented_speed h.arc
theorem cap : |a.o.p t| ≤ a.v i := speed_upper h.arc
theorem speed : a.v i - |a.o.p t| ≤ err a i * a.v i := by
  rw [mul_comm]; exact drift h.arc h.size
theorem H : |a.o.h t/a.H i-1| ≤ err a i/2 := (loss h.arc h.size).2
theorem wall :
    |a.o.j t| ≤ Rigidity.wall a.o t ∧
    Rigidity.wall a.o t ≤ √(a.o.e t)*small a i := wall_bounds h.arc h.size

end Site

end
end Tidal.Passage
