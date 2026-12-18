import Tidal.Sharp.Roots

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

variable {x : Core ℝ} {r : Polar}

theorem affine_norm (hr : r.valid) (a b : ℝ) :
    ‖(a:ℂ)*Tides.phase r-b‖^2 = a^2+b^2-2*a*b*r.h := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,Tides.phase]
  linear_combination a^2*hr.2.2

def size (x : Core ℝ) := (2*x.H*x.P)^2

theorem wing_norm (hx : x.Valid) (hr : r.valid) {c : ℝ}
    (hc : c = x.α ∨ c = x.β) :
    ‖wing x r c‖^2 = size x * (c*(1-2*x.y r.h)) := by
  have he := affine_norm hr (x.P^2) (2*x.H*x.P*c)
  simp only [Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat] at he
  have hu : x.α*x.β + c^2 = c := by
    rcases hc with rfl|rfl
    · linear_combination x.α*hx.sweep.sum
    · linear_combination x.β*hx.sweep.sum
  have hy : 2*x.H*x.y r.h = x.P*r.h := by
    have := hx.pos
    unfold Core.y
    field_simp
  rw [wing,he,size]
  linear_combination -x.P^2*hx.sweep.equation + 4*x.H^2*x.P^2*hu + 4*x.H*x.P^2*c*hy

theorem middle_norm (hx : x.Valid) (hr : r.valid) :
    ‖middle x r‖^2 = size x * (1+4*x.α*x.β-4*x.y r.h) := by
  have he := affine_norm hr (2*x.P^2) (2*x.H*x.P)
  simp only [Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat] at he
  have hu : -middle x r = 2*(x.P:ℂ)^2*Tides.phase r-2*x.H*x.P := by
    have ha : (x.α:ℂ)+x.β = 1 := by exact_mod_cast hx.sweep.sum
    unfold middle small large wing
    linear_combination -2*(x.H:ℂ)*x.P*ha
  have hy : 2*x.H*x.y r.h = x.P*r.h := by
    have := hx.pos
    unfold Core.y
    field_simp
  rw [← norm_neg,hu,he,size]
  linear_combination -4*x.P^2*hx.sweep.equation + 8*x.H*x.P^2*hy

theorem wing_ratio (hx : x.Valid) (hr : r.valid) :
    ‖large x r‖^2 = x.q^2*‖small x r‖^2 := by
  have he := (div_eq_iff hx.sweep.positive.ne').mp hx.sweep.ratio
  rw [large,small,wing_norm hx hr (.inl rfl),wing_norm hx hr (.inr rfl)]
  rw [he]
  ring

def cut (x : Core ℝ) (r : Polar) : ℝ := if passage r then x.α else x.β
def target (x : Core ℝ) (r : Polar) : ℝ := if passage r then x.first else x.last
def position (x : Core ℝ) (r : Polar) := x.y r.h-target x r

theorem transverse (hx : x.Valid) (hr : r.valid) :
    ‖wing x r (cut x r)‖^2-‖middle x r‖^2 =
      position x r * (size x * (4-2*cut x r)) := by
  have hc : cut x r = x.α ∨ cut x r = x.β := by unfold cut; split <;> simp
  have hd : 0 < 4-2*cut x r :=
    hc.elim (fun he => he.symm ▸ hx.sweep.sizes.1) (fun he => he.symm ▸ hx.sweep.sizes.2)
  have he : target x r = Pencil.center x.α x.β (cut x r) := by
    unfold target cut
    split <;> rfl
  rw [wing_norm hx hr hc,middle_norm hx hr,position,he,Pencil.center,
    mul_comm (size x) (4-_),← mul_assoc (_-_) _ (size x),sub_mul,div_mul_cancel₀ _ hd.ne']
  ring

end
end Tidal.Sharp
