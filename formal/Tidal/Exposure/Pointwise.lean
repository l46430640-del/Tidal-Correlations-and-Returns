import Tidal.Exposure.Charge

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Exposure
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse Landing
variable {o : Orbit} {a : Train} {s t u v A C r κ : ℝ} {i : ℕ}
  {j : ℕ → ℕ} {x y : ℕ → ℝ}
variable {K H n S p J φ : ℝ}

def coeff (U φ J : ℝ) := (1+U)*(1+φ) + U*J

theorem linear (hk : 1 ≤ K) (hn : 0 < n) (hh : 0 < H)
    (he : H/n ≤ K) (hs : S ≤ H) (hS : S ≤ |p|+|J|) (hφ : 0 ≤ φ) :
    n * coeff (S/n) (φ/n^2) (|J|/n) ≤
      2*(n+|p|+K^3*(φ/n+J^2/H)) := by
  have hp : 0 < K := zero_lt_one.trans_le hk
  have ht : H ≤ K*n := (div_le_iff₀ hn).mp he
  have hu : S ≤ K*n := hs.trans ht
  have hv : K ≤ K^3 := le_self_pow₀ hk (by decide)
  have ha : S*(|J|/n) ≤ K*|J| := by
    apply (mul_le_mul_of_nonneg_right hu (div_nonneg (abs_nonneg _) hn.le)).trans
    exact le_of_eq (by field_simp)
  have hb : (n+S)*(φ/n^2) ≤ 2*K^3*(φ/n) := by
    have hc : n + S ≤ 2*K^3*n := by
      linarith only [hu,mul_le_mul_of_nonneg_right hv hn.le,
        mul_le_mul_of_nonneg_right hk hn.le]
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ φ/n^2)).trans
      (le_of_eq (by field_simp))
  have hc : 2*K*|J| ≤ n + K^2*J^2/n := by
    field_simp
    have hd := sq_nonneg (n-K*|J|)
    rw [sub_sq,mul_pow,sq_abs] at hd
    linarith
  have hd : K^2*J^2/n ≤ K^3*(J^2/H) := by
    field_simp
    nlinarith only [ht,mul_le_mul_of_nonneg_left ht (sq_nonneg J)]
  rw [coeff,show n*((1+S/n)*(1+φ/n^2)+S/n*(|J|/n)) =
    n+S+(n+S)*(φ/n^2)+S*(|J|/n) by field_simp]
  linarith only [abs_nonneg p,ha,hb,hc,hd,hS,mul_le_mul_of_nonneg_right hk (abs_nonneg J),
    show 0 ≤ K^3*(J^2/H) by positivity]

def size (o : Orbit) (u : ℝ) := √(o.e u)/o.n u
def twistSq (o : Orbit) (u : ℝ) := o.φ u / o.n u ^ 2
def shear (o : Orbit) (u : ℝ) := |o.j u|/o.n u
def cost (o : Orbit) (u : ℝ) := coeff (size o u) (twistSq o u) (shear o u)

theorem nonneg (hu : o.a ≤ u) : 0 ≤ size o u := div_nonneg (sqrt_nonneg _) (o.npos hu).le

theorem twist_pos (hu : o.a ≤ u) : 0 < twistSq o u :=
  div_pos (o.φpos hu) (pow_pos (o.npos hu) _)

theorem shear_nonneg (hu : o.a ≤ u) : 0 ≤ shear o u :=
  div_nonneg (abs_nonneg _) (o.npos hu).le

theorem one_le (hu : o.a ≤ u) : 1 ≤ cost o u := by
  exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (nonneg hu)) (le_add_of_nonneg_right (twist_pos hu).le))
    (mul_nonneg (nonneg hu) (shear_nonneg hu))

theorem Strip.controls_cost (h : Strip o κ K t) (hu : u ∈ Icc o.a t) :
    o.n u * cost o u ≤ 2 * weight o K u := by
  refine linear h.one (o.npos hu.1) (o.hpos hu.1) (h.controls _ hu) ?_ ?_ (o.φpos hu.1).le
  · exact (sqrt_le_iff.mpr ⟨(o.hpos hu.1).le,(o.e_lt hu.1).le⟩)
  · apply sqrt_le_iff.mpr
    rw [Orbit.e,add_sq,sq_abs,sq_abs]
    exact ⟨by positivity,by linarith [mul_nonneg (abs_nonneg (o.p u)) (abs_nonneg (o.j u))]⟩

end
end Tidal.Exposure
