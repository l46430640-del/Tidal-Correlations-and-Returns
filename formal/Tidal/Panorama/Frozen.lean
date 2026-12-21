import Tidal.Panorama.Parameters

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Panorama
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}

def profile (a : Train) (i : ℕ) {x h z : ℝ} (hx : 1 < x) (hu : h^2+z^2 = 1) : Taub.Profile :=
  ⟨major x,dir a i*(1/x),h,z,by linarith only [below hx],
    by rw [mul_pow,← sq_abs,show |dir a i| = 1 by
        rcases (orientation a i).1 with hv|hv <;> simp [hv],one_pow,one_mul,product hx],hu⟩

def replace (g : Rotation) (m : Taub.Profile) : Rotation := {g with m := m}

theorem axial (f : Site a i t) :
    Zoom.axial (a.o.p t/a.o.h t) (a.o.j t/a.o.h t) = dir a i*(1/localRatio a.o t) := by
  let d := chartAt a 0 t 0
  have hh := a.o.hpos f.active
  have hp : 0 < dir a i*(a.o.p t/a.o.h t) := by
    rw [← mul_div_assoc,f.sign]
    exact div_pos (abs_pos.mpr f.nz) hh
  have ht := zero_lt_one.trans_le f.ge
  have he : Zoom.axial (a.o.p t/a.o.h t) (a.o.j t/a.o.h t)^2 = (1/localRatio a.o t)^2 := by
    have h : 2*d.radius = 1/localRatio a.o t := by
      change 2*(√(a.o.e t)/(2*a.o.h t)) = 1/(a.o.h t/√(a.o.e t))
      rw [one_div,inv_div,← mul_div_assoc,mul_div_mul_left _ _ two_ne_zero]
    rw [← h]
    exact d.axial_sq f.active
  rcases (orientation a i).1 with h|h
  · rw [h,one_mul] at hp ⊢
    apply (sq_eq_sq₀ _ (by positivity)).mp he
    rw [Zoom.axial,if_neg (not_lt.mpr hp.le)]
    exact sqrt_nonneg _
  rw [h,neg_one_mul] at hp ⊢
  apply neg_inj.mp
  rw [neg_neg]
  apply (sq_eq_sq₀ _ (by positivity)).mp ((neg_sq _).trans he)
  rw [Zoom.axial,if_pos (neg_pos.mp hp),neg_neg]
  exact sqrt_nonneg _

theorem local_axis (f : Site a i t) {g : Rotation}
    (hfit : Zoom.Exact (chartAt a c t θ) g h z) : g.m.N = major (localRatio a.o t) := by
  have hu := (Zoom.Chart.rad (chartAt a 0 t 0) f.active).2
  have ht : 1 < localRatio a.o t := (one_lt_div f.unit).mpr hu
  have hs : 1/2 < g.m.N := by
    rw [hfit.axis]
    have he := ((chartAt a c t θ).shape f.active).gaps
    linarith only [he.1,he.2]
  have he := g.m.vacuum
  have hw : g.m.P = dir a i*(1/localRatio a.o t) := hfit.speed.trans (axial f)
  have hd : dir a i^2 = 1 := by rcases (orientation a i).1 with hv|hv <;> norm_num [hv]
  rw [hw,mul_pow,hd,one_mul] at he
  have hx : (g.m.N-major (localRatio a.o t))*(g.m.N+major (localRatio a.o t)-1) = 0 := by
    linear_combination (product ht-he)/4
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (by linarith only [hs,below ht]))

end
end Tidal.Panorama
