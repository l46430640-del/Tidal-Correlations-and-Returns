import Tidal.Optics.Plane

open Set Filter Topology Real
namespace Tidal.Optics
noncomputable section
open Turn Tidal.Frame Tides Particle Spectral Residue
open scoped Matrix Classical

/-! Normalization before taking a limit is essential: neither
the boost nor the projectors in the rest frame need be bounded. -/

def amp (v : Velocity) := 1/v.G

structure Fast {ι : Type} (s : Scale ι) (v : ι → Velocity) (σ : s.K) : Prop where
  timelike : ∀ᶠ i in s.u, (v i).unit
  light : σ^2 = 1
  inverse : Read s (fun i => amp (v i)) 0
  x : Read s (fun i => (v i).x/(v i).G) 0
  y : Read s (fun i => (v i).y/(v i).G) 0
  b : Read s (fun i => (v i).b/(v i).G) σ

variable {ι : Type} {s : Scale ι}
  {m n : ι → Mat} {X Y : Three (Z s.K)}
  {f g u : ι → ℂ} {x y z : Z s.K}
variable {v : ι → Velocity} {σ : s.K}

def ratio (t x y z : ℝ) : Mat :=
  !![⟨1-x*x/(1+t),0⟩,⟨-(x*y/(1+t)),-z⟩,⟨-(x*z/(1+t)),y⟩;
     ⟨-(y*x/(1+t)),z⟩,⟨1-y*y/(1+t),0⟩,⟨-(y*z/(1+t)),-x⟩;
     ⟨-(z*x/(1+t)),-y⟩,⟨-(z*y/(1+t)),x⟩,⟨1-z*z/(1+t),0⟩]

theorem ratio_eq {v : Velocity} (h : v.unit) :
    (amp v:ℂ) • Boost.matrix v = ratio (amp v) (v.x/v.G) (v.y/v.G) (v.b/v.G) := by
  have hp := h.1
  have he : (1:ℝ)+amp v = (v.G+1)/v.G := by unfold amp; field_simp
  ext i j : 1
  apply Complex.ext
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp [ratio,Boost.matrix,Boost.gain,Boost.spatialPart,Boost.cross,he] <;>
      unfold amp <;> field_simp

theorem Fast.matrix (p : Fast s v σ) :
    MRead s (fun i => (amp (v i):ℂ) • Boost.matrix (v i)) (plane σ) := by
  have h₀ := (Read.one s).add p.inverse
  rw [add_zero] at h₀
  have hh := p.light
  have hx := p.x
  have hy := p.y
  have hb := p.b
  have h (f g : ι → ℝ) {a b : s.K} (hf : Read s f a) (hg : Read s g b) :
      Read s (fun i => f i*g i/(1+amp (v i))) (a*b) := by
    simpa only [div_one] using (hf.mul hg).div h₀ one_ne_zero
  refine MRead.congr (m := fun i => ratio (amp (v i)) ((v i).x/(v i).G)
    ((v i).y/(v i).G) ((v i).b/(v i).G)) ?_ (p.timelike.mono fun _ hi => (ratio_eq hi).symm)
  have hd := (Read.one s).sub (h _ _ hb hb)
  rw [← sq,hh,sub_self] at hd
  have hxx := (Read.one s).sub (h _ _ hx hx)
  have hyy := (Read.one s).sub (h _ _ hy hy)
  have hxy := (h _ _ hx hy).neg
  have hxz := (h _ _ hx hb).neg
  have hyz := (h _ _ hy hb).neg
  have hyx := (h _ _ hy hx).neg
  have hzx := (h _ _ hb hx).neg
  have hzy := (h _ _ hb hy).neg
  simp only [mul_zero,zero_mul,sub_zero,neg_zero] at hxx hyy hxy hxz hyz hyx hzx hzy
  have h₁ := Read.zero s
  intro i j
  fin_cases i <;> fin_cases j <;> constructor <;>
    simp [ratio,plane,Tides.unit] <;>
    first | assumption | exact hb.neg | simpa using hx.neg | simpa using hy.neg
end
end Tidal.Optics
