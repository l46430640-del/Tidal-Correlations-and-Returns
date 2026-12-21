import Tidal.Aperture.HalfAngle
import Tidal.Aperture.Fixed
import Tidal.Aperture.Limit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

variable {ι : Type} {l : Filter ι} [l.NeBot] {m : ι → ℕ}
  {Θ : ι → ℝ} {z : ℂ}

def inspect (a : Train) (i : ℕ) (θ : ℝ) :=
  S (pose a.o (outgoing a i) (turn (dir a i) θ))

theorem observe (hm : Tendsto m l atTop) (hx : 1 < x)
    (hp : Tendsto (fun i => Q a (m i)) l (𝓝 x))
    (hz : Tendsto (fun i => phase (width a (m i)) (Θ i)) l (𝓝 z)) :
    Tendsto (fun i => inspect a (m i) (Θ i)) l (𝓝 (value (speed x) z)) := by
  have hh := hm.eventually (bands a)
  refine on_sweep (Θ := fun i => turn (dir a (m i)) (Θ i)) hm
    (hh.mono fun _ hi => hi.right.1) hx hp (hz.congr' ?_)
  filter_upwards [hh] with i hi
  rw [direction,hi.right.2]
  exact (rotate (orientation a _).1 _ _).2.symm

theorem at_sign (hx : 1 < x) (σ : Zoom.Side) :
    value (speed x) ↑(σ.sign : ℝ) = ↑(Ranks.Kasner (σ.target x)) := by
  let y := (x+1/x)/2
  have hp := zero_lt_one.trans hx
  have he : 1 < y := by
    unfold y
    field_simp
    linarith only [sq_pos_of_pos (sub_pos.mpr hx)]
  have hv := ends he σ
  rw [Panorama.identify he hx (by unfold y; ring)] at hv
  rwa [show speed x = 1/y by unfold speed y; field_simp; ring]

/-- The whole Taub trace is visible on one slice. -/
theorem profile (hm : Tendsto m l atTop) (hx : 1 < x)
    (hp : Tendsto (fun i => Q a (m i)) l (𝓝 x)) (u : ℝ) :
    Tendsto (fun i => inspect a (m i) (angle (width a (m i)) u)) l
      (𝓝 (value (speed x) (path u))) :=
  observe hm hx hp (tendsto_const_nhds.congr fun _ => (pair_angle _ u).symm)

theorem at_pole (hm : Tendsto m l atTop) (hx : 1 < x)
    (hp : Tendsto (fun i => Q a (m i)) l (𝓝 x)) :
    Tendsto (fun i => inspect a (m i) 0) l (𝓝 ↑(Ranks.Kasner x)) := by
  have h := profile hm hx hp 0
  have he : path 0 = ↑(Zoom.Side.incoming.sign : ℝ) := by
    apply Complex.ext <;> norm_num [path,Zoom.Side.sign]
  rw [he,at_sign hx] at h
  simpa [angle,Zoom.Side.target] using h

theorem away (hm : Tendsto m l atTop) (hx : 1 < x)
    (hp : Tendsto (fun i => Q a (m i)) l (𝓝 x)) (hθ : cos θ ≠ 1) :
    Tendsto (fun i => inspect a (m i) θ) l (𝓝 ↑(Ranks.Kasner (x-1))) := by
  have ht := (endpoint hθ).comp ((tall a).comp hm)
  have he : (1:ℂ) = ↑(Zoom.Side.outgoing.sign : ℝ) := by simp [Zoom.Side.sign]
  rw [he] at ht
  have hl := observe (Θ := fun _ => θ) hm hx hp ht
  rw [at_sign hx] at hl
  exact hl

end
end Tidal.Aperture
