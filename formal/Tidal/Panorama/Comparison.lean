import Tidal.Panorama.Rotation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Panorama
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}

def defect (a : Train) (i : ℕ) (t θ h z : ℝ) :=
  67*small a i + max |tilt (a.o.s t) θ-h| |spin (a.o.s t) θ-z|

theorem start (f : Site a i t) (e : Estimate a i x) (hu : h^2+z^2 = 1) (c θ : ℝ) :
    ∃ g : Rotation, g.m = profile a i e.large hu ∧
      ‖(chartAt a c t θ).chart 0 0-g.model 0 0‖ ≤ defect a i t θ h z := by
  let d := chartAt a c t θ
  obtain ⟨g,hg⟩ := Zoom.exact_model (d := d) f.active hu
  let m := profile a i e.large hu
  have hs : 0 < small a i := exp_pos _
  have ht : small a i ≤ 1 := by
    have he := f.late
    unfold err at he
    nlinarith only [he]
  have hn : 2*|g.m.N-m.N| ≤ 66*small a i := by
    rw [local_axis f hg,abs_sub_comm]
    change 2*|major x-major (localRatio a.o t)| ≤ _
    linarith only [e.axis f,hs]
  have hp : |g.m.P-m.P| ≤ 66*small a i := by
    rw [hg.speed]
    change |Zoom.axial (a.o.p t/a.o.h t) (a.o.j t/a.o.h t)-dir a i*(1/x)| ≤ _
    rw [axial f,← mul_sub,abs_dir,abs_sub_comm]
    exact (e.speed f).trans (mul_le_mul_of_nonneg_left (show err a i ≤ small a i by
      rw [err,sq]; exact mul_le_of_le_one_left hs.le ht) (by norm_num))
  have hw : d.wall ≤ small a i := by
    change Rigidity.wall a.o t/a.o.h t ≤ _
    rw [div_le_iff₀ (a.o.hpos f.active),mul_comm]
    exact f.wall.2.trans (mul_le_mul_of_nonneg_right f.wave_le hs.le)
  refine ⟨replace g m,rfl,(norm_sub_le_norm_sub_add_norm_sub _ (g.model 0 0) _).trans
    ((add_le_add hg.bound (seed_error g m hg.tilt hg.spin hn hp)).trans ?_)⟩
  change max d.wall (max |tilt (a.o.s t) θ-h| |spin (a.o.s t) θ-z|)+66*small a i ≤ _
  have hq := (abs_nonneg (tilt (a.o.s t) θ-h)).trans
    (le_max_left _ |spin (a.o.s t) θ-z|)
  rw [defect,← le_sub_iff_add_le,max_le_iff]
  constructor <;> linarith only [hw,hq,hs]

end
end Tidal.Panorama
