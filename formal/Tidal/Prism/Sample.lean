import Tidal.Panorama.Comparison
import Tidal.Expansion.Moments

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

/-! Measure the axial speed in units of √E before forming the Weyl matrix.
Both matrices then have regular polynomial expressions even at √E/H = 0. -/

abbrev State := Fin 8 → ℝ

def point (o : Orbit) (t θ : ℝ) : State :=
  ![o.n t/o.h t, √(o.φ t)/o.h t, √(o.e t)/o.h t, o.p t/√(o.e t),
    o.j t/√(o.e t), Rigidity.wall o t/o.h t, tilt (o.s t) θ, spin (o.s t) θ]

def image (g : Rotation) (k d : ℝ) : State :=
  ![g.n 0,g.D 0,k,d,0,0,g.m.h,g.m.z]

theorem bounded (g : Rotation) (hk : |x| ≤ 1) (hd : |d| = 1) : ‖image g x d‖ ≤ 1 := by
  have hn := g.limits 0
  have hy : |g.m.h| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (by
    linarith only [g.m.unit,sq_nonneg g.m.z])
  have hz : |g.m.z| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (by
    linarith only [g.m.unit,sq_nonneg g.m.h])
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  fin_cases j <;> simp [image,hk,hd,hy,hz,hn.2.2.1,abs_of_nonneg hn.1,hn.2.1]

theorem direction (f : Site a i t) :
    |a.o.p t/√(a.o.e t)-dir a i| ≤ err a i := by
  rw [← abs_dir a i, mul_sub,← mul_div_assoc,f.sign,
    show dir a i*dir a i = 1 by rcases (orientation a i).1 with h|h <;> simp [h],
    div_sub_one f.unit.ne',abs_div,abs_of_pos f.unit,div_le_iff₀ f.unit,
    abs_of_nonpos (sub_nonpos.mpr f.p_le),neg_sub]
  exact f.missing

theorem locate (f : Site a i t) (e : Estimate a i x) (hu : h^2+z^2 = 1) (θ : ℝ) :
    ∃ g : Rotation, g.m = profile a i e.large hu ∧
      ‖point a.o t θ - image g (1/x) (dir a i)‖ ≤ defect a i t θ h z := by
  obtain ⟨g,hg,hb⟩ := start f e hu 0 θ
  let B := defect a i t θ h z
  have hs : 0 < small a i := exp_pos _
  have he : err a i ≤ small a i := by
    have hl := f.late
    unfold err at hl ⊢
    nlinarith only [hl,hs]
  have hh := a.o.hpos f.active
  have hh₁ : |tilt (a.o.s t) θ-h| ≤ B := le_add_of_nonneg_of_le (by positivity) (le_max_left ..)
  have hz₁ : |spin (a.o.s t) θ-z| ≤ B := le_add_of_nonneg_of_le (by positivity) (le_max_right ..)
  have hl : 67*small a i ≤ B := le_add_of_nonneg_right ((abs_nonneg _).trans (le_max_left ..))
  have hS : small a i ≤ B := by linarith only [hl,hs]
  have hj : |a.o.j t/√(a.o.e t)| ≤ B := by
    rw [abs_div,abs_of_pos f.unit,div_le_iff₀ f.unit]
    exact f.wall.1.trans (f.wall.2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hS f.unit.le))
  have hw : |Rigidity.wall a.o t/a.o.h t| ≤ B := by
    rw [abs_div,abs_of_pos hh,abs_of_nonneg ((abs_nonneg _).trans f.wall.1),div_le_iff₀ hh]
    exact f.wall.2.trans (by rw [mul_comm]; exact mul_le_mul hS f.wave_le f.unit.le (hs.le.trans hS))
  have hp := (direction f).trans (he.trans hS)
  have hk : |√(a.o.e t)/a.o.h t-1/x| ≤ B := by
    rw [abs_sub_comm,show √(a.o.e t)/a.o.h t = 1/localRatio a.o t by rw [localRatio,one_div,inv_div]]
    exact (e.speed f).trans (by linarith only [he,hl,hs])
  rw [Prod.norm_def] at hb
  have hb₀ (j : Fin 8) := (norm_le_pi_norm _ j).trans (le_of_max_le_left hb)
  have hn : |a.o.n t/a.o.h t-g.n 0| ≤ B := by
    simpa [chartAt,Chart.chart,Chart.field,Chart.clock,Chart.H,Zoom.pack,Zoom.coords,pose,
      Rotation.model,Rotation.state] using hb₀ 0
  have hD : |√(a.o.φ t)/a.o.h t-g.D 0| ≤ B := by
    simpa [chartAt,Chart.chart,Chart.field,Chart.clock,Chart.H,Zoom.pack,Zoom.coords,pose,
      Rotation.model,Rotation.state] using hb₀ 2
  refine ⟨g,hg,(pi_norm_le_iff_of_nonneg (hs.le.trans hS)).mpr fun j => ?_⟩
  rw [abs_div] at hj hw
  fin_cases j <;> simp [point,image,hg,profile,-one_div] <;> assumption

end
end Tidal.Prism
