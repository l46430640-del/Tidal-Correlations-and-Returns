import Tidal.Guard.Quadratic

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics Precision Cost
open scoped Matrix Classical

/-! A fixed fraction of the distance to a pole allows a definite relative
error even without asymptotic information about the observer. -/

private abbrev Small (f : ℝ → ℂ) := Tendsto f atTop (𝓝 0)

-- A quadratic in t^2 that vanishes asymptotically at 1,2,3 has small coefficients.
private theorem interpolate (a b c : ℝ → ℂ)
    (h : ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ 3 → Small fun i => a i+b i*t^2+c i*t^4) :
    Small a ∧ Small b ∧ Small c := by
  have x := h 1 one_ne_zero (by norm_num)
  have y := h 2 two_ne_zero (by norm_num)
  have z := h 3 (by norm_num) (by norm_num)
  have hc : Small c := by
    have he := (((x.const_mul 5).sub (y.const_mul 8)).add (z.const_mul 3)).div_const 120
    norm_num only [mul_zero,sub_zero,add_zero,zero_div] at he
    exact he.congr' (.of_forall fun i => by ring)
  have hb : Small b := by
    have he := ((y.sub x).sub (hc.const_mul 15)).div_const 3
    norm_num only [mul_zero,sub_zero,zero_div] at he
    exact he.congr' (.of_forall fun i => by ring)
  have he := (x.sub hb).sub hc
  rw [sub_zero,sub_zero] at he
  exact ⟨he.congr' (.of_forall fun i => by ring),hb,hc⟩

private def deficit (a b c d t : ℂ) :=
  (1+a*t+b*t^2+c*t^3)^2-(1-d*t)^3

-- A square of a cubic cannot converge at these six points to (1-d*t)^3:
-- its cubic coefficient would tend to d^3/16, while its square tends to zero.
private theorem obstruction {d : ℂ} (hd : d ≠ 0) (a b c : ℝ → ℂ)
    (h : ∀ t : ℂ, ‖t‖ ≤ 3 → Small fun i => deficit (a i) (b i) (c i) d t) : False := by
  obtain ⟨h1,h3,_⟩ := interpolate (fun i => 2*a i+3*d)
      (fun i => 2*c i+2*a i*b i+d^3) (fun i => 2*b i*c i) (by
    intro t ht h3
    have e := ((h t h3).sub (h (-t) (by rwa [norm_neg]))).div_const (2*t)
    rw [sub_zero,zero_div] at e
    refine e.congr' (.of_forall fun i => ?_)
    dsimp [deficit]
    field_simp
    ring)
  obtain ⟨h2,_,h6⟩ := interpolate (fun i => (a i)^2+2*b i-3*d^2)
      (fun i => (b i)^2+2*a i*c i) (fun i => (c i)^2) (by
    intro t ht h3
    have e := ((h t h3).add (h (-t) (by rwa [norm_neg]))).div_const (2*t^2)
    rw [add_zero,zero_div] at e
    refine e.congr' (.of_forall fun i => ?_)
    dsimp [deficit]
    field_simp
    ring)
  have A : Tendsto a atTop (𝓝 ((0-3*d)/2)) :=
    ((h1.sub_const (3*d)).div_const 2).congr' (.of_forall fun i => by ring)
  have B : Tendsto b atTop (𝓝 ((0-((0-3*d)/2)^2+3*d^2)/2)) :=
    (((h2.sub (A.pow 2)).add_const (3*d^2)).div_const 2).congr'
      (.of_forall fun i => by ring)
  have C := ((h3.sub ((A.const_mul 2).mul B)).sub_const (d^3)).div_const 2
  have hc : Tendsto c atTop (𝓝 (d^3/16)) := by
    convert C.congr' (show _ =ᶠ[atTop] c from .of_forall fun i => by ring) using 2
    ring
  exact (pow_ne_zero 2 (div_ne_zero (pow_ne_zero 3 hd) (by norm_num : (16:ℂ) ≠ 0)))
    (tendsto_nhds_unique (hc.pow 2) h6)

private theorem samples {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    {M : Mat} (hM : Tide M) (ho : Outside (special M)) :
    ∃ a b c : ℂ, ∀ t : ℂ, ‖t‖ ≤ 3 → ∃ N : Mat,
      Tide N ∧ invariant N ≠ 0 ∧ weight (M-N) ≤ u * clearance M ∧
      deficit a b c (↑u/3) t = (special N-special M)/special M * (1-↑u/3*t)^3 := by
  obtain ⟨E,hE,hsize,hQ⟩ := normal hM (hM.strict ho)
  have hi := norm_pos_iff.mp (signal ho)
  have hj : Matrix.trace (M^3) ≠ 0 := by
    intro hh
    exact ho.ne (by simp [special,hh])
  let d : ℂ := ↑u/3
  have hd : ‖d‖ = u/3 := by simp [d,abs_of_pos hu]
  refine ⟨-3*d*Matrix.trace (M^2*E)/Matrix.trace (M^3),
    3*d^2*Matrix.trace (M*E^2)/Matrix.trace (M^3),
    -d^3*Matrix.trace (E^3)/Matrix.trace (M^3),fun t ht => ?_⟩
  let N := M - (d*t) • E
  have hz : ‖d*t‖ ≤ u := by
    rw [norm_mul,hd]
    nlinarith only [mul_le_mul_of_nonneg_left ht hu.le]
  have hne : 1-d*t ≠ 0 := sub_ne_zero.mpr (by
    intro hh
    rw [← hh,norm_one] at hz
    exact hu'.not_ge hz)
  have hI : invariant N = (1-d*t)*invariant M := hQ _
  refine ⟨N,hM.sub (hE.scale _),hI.symm ▸ (mul_ne_zero hne hi),?_,?_⟩
  · unfold N
    rw [sub_sub_cancel,weight,power_smul,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _),← weight,hsize]
    exact mul_le_mul_of_nonneg_right hz (clearance_nonneg _)
  have hJ := cubic_sub M ((d*t) • E)
  rw [smul_pow,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,smul_pow,Matrix.trace_smul,smul_eq_mul] at hJ
  have hf : Matrix.trace (N^3) = _ := sub_eq_iff_eq_add.mp hJ
  unfold deficit
  change _ = (6*Matrix.trace (N^3)^2/invariant N^3 -
    6*Matrix.trace (M^3)^2/invariant M^3)/(6*Matrix.trace (M^3)^2/invariant M^3)*(1-d*t)^3
  have hk : 1 + -3*d*Matrix.trace (M^2*E)/Matrix.trace (M^3)*t +
      3*d^2*Matrix.trace (M*E^2)/Matrix.trace (M^3)*t^2 +
      -d^3*Matrix.trace (E^3)/Matrix.trace (M^3)*t^3 = Matrix.trace (N^3)/Matrix.trace (M^3) := by
    rw [hf]
    field_simp
    ring
  rw [hI,hk,show (↑u:ℂ)/3 = d from rfl]
  field_simp

/-- Each fixed fractional budget permits an error bounded below by a positive
fraction of the actual index, even among structured reports. -/
theorem indexSensitivity {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : Mat, Tide M → Outside (special M) →
      ∃ N : Mat, Tide N ∧ invariant N ≠ 0 ∧ weight (M-N) ≤ u * clearance M ∧
        c*‖special M‖ < ‖special N-special M‖ := by
  by_contra! hn
  choose M hM ho h using fun i : ℝ => hn _ (exp_pos (-i))
  choose a b c h' using fun i => samples hu hu' (hM i) (ho i)
  apply obstruction (d := ↑u/3) (div_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne')
    (by norm_num)) a b c
  intro t ht
  have hh := tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hm := hh.mul_const ‖(1-(↑u:ℂ)/3*t)^3‖
  rw [zero_mul] at hm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hm
  obtain ⟨N,hN,hi,he,hf⟩ := h' i t ht
  rw [hf,norm_mul,norm_div]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (norm_pos_iff.mpr (ho i).ne)).mpr (h i N hN hi he)) (norm_nonneg _)

end
end Tidal.Guard
