import Tidal.Optics.Projector

open Set Filter Topology Real
namespace Tidal.Optics
noncomputable section
open Turn Tidal.Frame Tides Particle Spectral Residue
open scoped Matrix Classical

/-! The three numerical inputs from a rest frame. We order
only the star; the other two roots can always be exchanged. -/

def power (M : Mat) := ∑ i, ∑ j, Complex.normSq (M i j)
def weight (M : Mat) := √(power M)

theorem trace_power (M : Mat) : Matrix.trace (Mᴴ*M) = (power M:ℂ) := by
  simp only [power,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  rw [Finset.sum_comm]
  rfl

def gain (M : Mat) (x y z : ℂ) :=
  (1+weight (pol M x y z)+weight (pol M y z x)+weight (pol M z x y))/4

/-- Reverse the ordering for the negative crossing: there the unpaired side is shortest. -/
def order (low : Bool) (x : ℂ) := if low then -‖x‖ else ‖x‖

structure Star (M : Mat) (x y z : ℂ) (low : Bool := false) : Prop where
  spectrum : Spectrum M x y z
  simple : Simple x y z
  long : order low x < order low z
  longer : order low y < order low z

variable {M U V : Mat} {x y z a b c : ℂ} {low : Bool}

theorem Star.largest (p : Star M x y z low) (h : Eigen M c) :
    c = z ∨ Optics.order low c < Optics.order low z := by
  rcases (p.spectrum c).mp h with rfl|rfl|rfl
  · exact .inr p.long
  · exact .inr p.longer
  exact .inl rfl

theorem Star.order (p : Star M x y z low) (h : Star M a b c low) :
    z = c ∧ (x = a ∧ y = b ∨ x = b ∧ y = a) := by
  have hl := p.largest ((h.spectrum c).mpr (.inr (.inr rfl)))
  have hr := h.largest ((p.spectrum z).mpr (.inr (.inr rfl)))
  have he : z = c := hr.resolve_right fun hc => hc.not_ge
    (hl.elim (fun h => (congrArg (Optics.order low) h).le) LT.lt.le)
  subst c
  have hx := (h.spectrum x).mp ((p.spectrum x).mpr (.inl rfl))
  have hy := (h.spectrum y).mp ((p.spectrum y).mpr (.inr (.inl rfl)))
  refine ⟨rfl,?_⟩
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;>
    first | exact .inl ⟨hx,hy⟩ | exact .inr ⟨hx,hy⟩ | exact (p.simple.xz hx).elim |
      exact (p.simple.yz hy).elim | exact (p.simple.xy (hx.trans hy.symm)).elim

structure Data where
  magnitude : ℝ
  m : ℝ
  G : ℝ

def extract (M : Mat) (x y z : ℂ) : Data := ⟨‖z‖,weight (pol M z x y),gain M x y z⟩

def finite (M : Mat) (low : Bool := false) := ∃ x y z, Star M x y z low

def result (M : Mat) (low : Bool := false) : Data :=
  if h : finite M low then
    extract M h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
  else ⟨0,0,0⟩

theorem Star.unique (p : Star M x y z low) (q : Star M a b c low) :
    extract M x y z = extract M a b c := by
  obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := p.order q
  · rfl
  simp only [extract,gain,flip M z x y,flip M x y z,flip M y z x]
  congr 3
  ring

theorem Star.read (p : Star M x y z low) : result M low = extract M x y z := by
  have h : finite M low := ⟨x,y,z,p⟩
  rw [result,dif_pos h]
  exact Star.unique h.choose_spec.choose_spec.choose_spec p

theorem Star.similarity (p : Star M x y z low) (h : V*U = 1) : Star (U*M*V) x y z low :=
  ⟨fun t => (similar h M t).trans (p.spectrum t),p.simple,p.long,p.longer⟩

theorem Star.scale (p : Star M x y z low) (h : c ≠ 0) : Star (c • M) (c*x) (c*y) (c*z) low := by
  have hp := norm_pos_iff.mpr h
  have he (u : ℂ) : Optics.order low (c*u) = ‖c‖*Optics.order low u := by
    cases low <;> simp [Optics.order]
  refine ⟨?_,⟨mt (mul_right_inj' h).mp p.simple.xy,mt (mul_right_inj' h).mp p.simple.xz,
    mt (mul_right_inj' h).mp p.simple.yz⟩,?_,?_⟩
  · intro t
    obtain ⟨u,rfl⟩ : ∃ u, t = c*u := ⟨_,(mul_div_cancel₀ t h).symm⟩
    rw [scaled h,p.spectrum,mul_right_inj' h,mul_right_inj' h,mul_right_inj' h]
  · simpa only [he] using mul_lt_mul_of_pos_left p.long hp
  simpa only [he] using mul_lt_mul_of_pos_left p.longer hp

variable {r : Polar} {v : Velocity} {ℓ : ℝ}

def turn (v : Velocity) (M : Mat) := Boost.matrix v * M * (Boost.matrix v)ᵀ

theorem arrive (p : Star (A r) x y z low) (hr : r.valid) (hl : 0 < ℓ) (hv : v.unit) :
    Star (Boost.rest r ℓ v) (factor r ℓ*x) (factor r ℓ*y) (factor r ℓ*z) low := by
  have he : physical r ℓ = factor r ℓ • A r := physical_eq hr ℓ
  rw [Boost.rest,he]
  exact (p.scale (factor_ne hr hl)).similarity (Boost.orthogonal hv)

theorem film (hr : r.valid) (hl : 0 < ℓ) (hv : v.unit) (x y z : ℂ) :
    pol (Boost.rest r ℓ v) (factor r ℓ*x) (factor r ℓ*y) (factor r ℓ*z) =
      turn v (pol (A r) x y z) := by
  have he : physical r ℓ = factor r ℓ • A r := physical_eq hr ℓ
  rw [Boost.rest,he,rotate (Boost.orthogonal hv),scale (factor_ne hr hl)]
  rfl

end
end Tidal.Optics
