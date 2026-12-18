import Tidal.Spectrum.Triangle
import Tidal.Boost.Orthogonal
import Tidal.Ranks.Calibration

open Set Filter Topology Real
namespace Tidal.Spectral
noncomputable section
open Turn Tidal.Frame Residue Tides
open scoped Classical

open Particle

/-! Exact inversion in a moving rest frame, independent of the
passage approximation. The ratio uses all eigenvalues as a set. -/

def moduli (M : Mat) := norm '' {z | Eigen M z}
def ratio (M : Mat) := sSup (moduli M) / sInf (moduli M)

variable {I J u v w a : ℂ} {M : Mat} {r : Polar} {ℓ : ℝ} {V : Velocity}

theorem Sorted.ratio_eq (h : Sorted I J u v w) (ha : a ≠ 0)
    (hm : Spectrum M (a*u) (a*v) (a*w)) : ratio M = ‖w‖/‖v‖ := by
  have he : IsLeast (moduli M) ‖a*v‖ := by
    refine ⟨⟨_,(hm _).mpr (.inr (.inl rfl)),rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    rcases (hm b).mp hb with rfl|rfl|rfl <;> simp only [norm_mul] <;>
      exact mul_le_mul_of_nonneg_left (by first | exact h.lower | exact h.lower.trans h.upper |
        exact le_rfl) (norm_nonneg _)
  have hg : IsGreatest (moduli M) ‖a*w‖ := by
    refine ⟨⟨_,(hm _).mpr (.inr (.inr rfl)),rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    rcases (hm b).mp hb with rfl|rfl|rfl <;> simp only [norm_mul] <;>
      exact mul_le_mul_of_nonneg_left (by first | exact h.upper | exact h.lower.trans h.upper |
        exact le_rfl) (norm_nonneg _)
  rw [ratio,hg.csSup_eq,he.csInf_eq,norm_mul,norm_mul,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ha)]

theorem calibration (hr : r.valid) (hl : 0 < ℓ) (hv : V.unit) (he : event r) :
    let M := Boost.rest r ℓ V
    let q := ratio M
    1 < q ∧
    (passage r → special M = ↑(Cuts.passage (q^2))) ∧
    (finish r → q < 2 ∧ special M = ↑(Cuts.era (q^2)) ∧
      1+Ranks.decode (special M).re = q) := by
  obtain ⟨u,v,w,h⟩ := sorted (quad (data r)) (cubic (data r))
  have hs := full hr hl h.toSplit
  have hm : Spectrum (Boost.rest r ℓ V) (factor r ℓ*u) (factor r ℓ*v) (factor r ℓ*w) :=
    fun z => (similar (Boost.orthogonal hv) _ z).trans (hs z)
  dsimp only
  rw [h.ratio_eq (factor_ne hr hl) hm,Boost.index hv hr hl]
  have ha : Outside (S r) := by
    rcases he with h|h
    · exact ⟨h.1,.inl h.2⟩
    exact ⟨h.1,.inr h.2⟩
  obtain ⟨_,hq,hc⟩ := h.results ha
  refine ⟨hq,?_,?_⟩
  · intro hp
    exact (hc.resolve_right fun hg => (not_lt_of_ge zero_le_one)
      (hg.1.trans hp.2)).2.2
  intro hf
  obtain ⟨_,_,hb,he⟩ := hc.resolve_left fun hg => (not_lt_of_ge zero_le_one)
    (hf.2.trans hg.1)
  refine ⟨hb,he,?_⟩
  rw [S,he,Complex.ofReal_re]
  have hh : ‖w‖/‖v‖-1 ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hq,by linarith⟩
  have hd := Ranks.inverse hh
  rw [Ranks.height,add_sub_cancel] at hd
  rw [hd,add_sub_cancel]

theorem passage_stable {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    27*|x-y| ≤ 4*(x-1)*(y-1)*|Cuts.passage x-Cuts.passage y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm,abs_sub_comm (Cuts.passage x),mul_right_comm 4]
    exact this hy hx (not_le.mp h).le
  have hu := sub_pos.mpr hx
  have hv := sub_pos.mpr hy
  have hf (a : ℝ) (ha : 0 < a-1) :
      Cuts.passage a = -(27/4)*((a-1)⁻¹+2*((a-1)⁻¹)^2+((a-1)⁻¹)^3) := by
    unfold Cuts.passage
    field_simp
    ring
  have hi : (x-1)⁻¹ ≤ (y-1)⁻¹ := inv_anti₀ hv (sub_le_sub_right h _)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  rw [hf _ hu,hf _ hv]
  have ht : 27*(x-y) = 4*(x-1)*(y-1)*(27/4*((y-1)⁻¹-(x-1)⁻¹)) := by
    field_simp
    ring
  rw [ht]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [pow_le_pow_left₀ (by positivity) hi 2,pow_le_pow_left₀ (by positivity) hi 3]

end
end Tidal.Spectral
