import Tidal.Latitude.Resolution
import Tidal.Panorama.Accuracy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}

theorem smaller (h : Fast s b g) (hc : ∀ᶠ i in s.u, |f i| ≤ |g i|) : Fast s b f := by
  apply squeezed (g := fun i => exp (b i)*|g i|) h.abs
  filter_upwards [hc] with i hi
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left hi (exp_pos _).le

structure Near {ι : Type} (s : Scale ι) (b f g : ι → ℝ) (x : s.K) : Prop where
  actual : Read s f x
  model : Read s g x
  error : Fast s b (fun i => f i-g i)

namespace Near

theorem fixed (b : ι → ℝ) (h : Read s f x) : Near s b f f x :=
  ⟨h,h,by simpa [Fast] using Read.zero s⟩

theorem vanish (h : Read s f 0) (hh : Fast s b f) : Near s b f (fun _ => 0) 0 :=
  ⟨h,Read.zero s,by simpa using hh⟩

theorem add (h : Near s b f g x) (k : Near s b l r y) :
    Near s b (fun i => f i+l i) (fun i => g i+r i) (x+y) :=
  ⟨h.actual.add k.actual,h.model.add k.model,
    (h.error.add k.error).congr (.of_forall fun _ => by ring)⟩

theorem sub (h : Near s b f g x) (k : Near s b l r y) :
    Near s b (fun i => f i-l i) (fun i => g i-r i) (x-y) :=
  ⟨h.actual.sub k.actual,h.model.sub k.model,
    (h.error.sub k.error).congr (.of_forall fun _ => by ring)⟩

theorem mul (h : Near s b f g x) (k : Near s b l r y) :
    Near s b (fun i => f i*l i) (fun i => g i*r i) (x*y) :=
  ⟨h.actual.mul k.actual,h.model.mul k.model,
    ((h.error.mul k.actual).add (k.error.mul h.model)).congr (.of_forall fun _ => by ring)⟩

theorem sq (h : Near s b f g x) : Near s b (fun i => f i^2) (fun i => g i^2) (x^2) := by
  simpa only [pow_two] using h.mul h

theorem absolute (h : Near s b f g x) : Near s b (fun i => |f i|) (fun i => |g i|) |x| :=
  ⟨h.actual.abs,h.model.abs,smaller h.error (.of_forall fun _ => abs_abs_sub_abs_le_abs_sub ..)⟩

theorem inv (h : Near s b f g x) (hx : x ≠ 0) :
    Near s b (fun i => (f i)⁻¹) (fun i => (g i)⁻¹) x⁻¹ := by
  refine ⟨h.actual.inv hx,h.model.inv hx,
    ((h.error.neg.mul (h.model.inv hx)).mul (h.actual.inv hx)).congr ?_⟩
  filter_upwards [h.actual.nonzero hx,h.model.nonzero hx] with i hi hj
  field_simp
  ring

theorem div (h : Near s b f g x) (k : Near s b l r y) (hy : y ≠ 0) :
    Near s b (fun i => f i/l i) (fun i => g i/r i) (x/y) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv hy)

theorem joint (hf : Read s f 0) (hg : Read s g 0) (h : Fast s (b/2) f) (k : Fast s (b/2) g) :
    Near s b (fun i => f i*g i) (fun _ => 0) 0 :=
  vanish (by simpa only [zero_mul] using hf.mul hg) (h.pair k)

end Near

end
end Tidal.Summits
