import Tidal.Precision.Triangle

open Set Filter Topology Real
namespace Tidal.Dial
noncomputable section
open scoped Matrix Classical
open Tides Spectral Optics Residue Tidal.Frame Particle

/-! Use the two trace coefficients even for a noisy, potentially
nonsymmetric report. Only five real readings enter the clock:
the three squared root moduli and the two Frobenius powers. -/

def I (M : Mat) := Matrix.trace (M^2)/2
def J (M : Mat) := Matrix.trace (M^3)/3
def radii (M : Mat) := (fun z : ℂ => ‖z‖^2) '' {z | Root (I M) (J M) z}
def small (M : Mat) := sInf (radii M)
def large (M : Mat) := sSup (radii M)
def middle (M : Mat) := ‖J M‖^2/(small M*large M)
def total (M : Mat) := small M + large M

def q (M : Mat) := √(large M/small M)
def fraction (M : Mat) := middle M / total M
def radius (M : Mat) := small M * large M / total M^2
def position (M : Mat) := (1+4*radius M-fraction M)/(4-2*fraction M)
def axis (M : Mat) := 1 - power (M^2)/(power M*total M)
def width (M : Mat) :=
  4*radius M*(1-2*position M)*(2*fraction M+3*axis M-1)
def rate (M : Mat) := (1+axis M+2*position M)/((1+axis M)^2-4*radius M)
def clock (M : Mat) := √(√(width M/power M))*rate M

variable {M N U : Mat} {u v w : ℂ}

theorem extremes (h : Split (I M) (J M) u v w) (hl : ‖v‖ ≤ ‖w‖) :
    small M = min (‖u‖^2) (‖v‖^2) ∧ large M = max (‖u‖^2) (‖w‖^2) := by
  have h' := pow_le_pow_left₀ (norm_nonneg v) hl 2
  have ha : IsLeast (radii M) (min (‖u‖^2) (‖v‖^2)) := by
    constructor
    · rcases le_total (‖u‖^2) (‖v‖^2) with he|he
      · exact ⟨u,h.roots.mpr (.inl rfl),(min_eq_left he).symm⟩
      exact ⟨v,h.roots.mpr (.inr (.inl rfl)),(min_eq_right he).symm⟩
    rintro _ ⟨x,hx,rfl⟩
    rcases h.roots.mp hx with rfl|rfl|rfl <;> grind
  have hb : IsGreatest (radii M) (max (‖u‖^2) (‖w‖^2)) := by
    constructor
    · rcases le_total (‖u‖^2) (‖w‖^2) with he|he
      · exact ⟨w,h.roots.mpr (.inr (.inr rfl)),(max_eq_right he).symm⟩
      exact ⟨u,h.roots.mpr (.inl rfl),(max_eq_left he).symm⟩
    rintro _ ⟨x,hx,rfl⟩
    rcases h.roots.mp hx with rfl|rfl|rfl <;> grind
  exact ⟨ha.csInf_eq,hb.csSup_eq⟩

theorem ordered (h : Sorted (I M) (J M) u v w) :
    small M = ‖v‖^2 ∧ large M = ‖w‖^2 := by
  obtain ⟨a,b⟩ := extremes h.toSplit (h.lower.trans h.upper)
  exact ⟨a.trans (min_eq_right (pow_le_pow_left₀ (norm_nonneg v) h.lower 2)),
    b.trans (max_eq_right (pow_le_pow_left₀ (norm_nonneg u) h.upper 2))⟩

theorem scale (c : ℂ) (M : Mat) :
    small (c • M) = ‖c‖^2*small M ∧ large (c • M) = ‖c‖^2*large M ∧
    middle (c • M) = ‖c‖^2*middle M := by
  obtain ⟨x,y,z,h⟩ := sorted (I M) (J M)
  have hi : I (c • M) = c^2 * I M := by
    rw [I,smul_pow,Matrix.trace_smul,smul_eq_mul,I,mul_div_assoc]
  have hj : J (c • M) = c^3 * J M := by
    rw [J,smul_pow,Matrix.trace_smul,smul_eq_mul,J,mul_div_assoc]
  have hs : Sorted (I (c • M)) (J (c • M)) (c*x) (c*y) (c*z) := by
    rw [hi,hj]
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · linear_combination c*h.sum
    · linear_combination c^2*h.pair
    · linear_combination c^3*h.prod
    · simpa only [norm_mul] using mul_le_mul_of_nonneg_left h.lower (norm_nonneg c)
    simpa only [norm_mul] using mul_le_mul_of_nonneg_left h.upper (norm_nonneg c)
  obtain ⟨hl,hu⟩ := ordered hs
  rw [norm_mul,mul_pow,← (ordered h).1] at hl
  rw [norm_mul,mul_pow,← (ordered h).2] at hu
  refine ⟨hl,hu,?_⟩
  by_cases hc : c = 0
  · rw [middle,hj,hc]; simp
  rw [middle,hj,norm_mul,norm_pow,mul_pow,hl,hu,middle]
  have hn := norm_pos_iff.mpr hc
  rw [show (‖c‖^3)^2 * ‖J M‖^2 = ‖c‖^4*(‖c‖^2*‖J M‖^2) by ring,
    show ‖c‖^2*small M*(‖c‖^2*large M) = ‖c‖^4*(small M*large M) by ring,
    mul_div_mul_left _ _ (by positivity : ‖c‖^4 ≠ 0),mul_div_assoc]

end
end Tidal.Dial
