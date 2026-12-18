import Tidal.Flux.Rectangle

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! All visits to the low density n = 1/(4^b (b+1)^3),
anywhere up to the end of the band. The bounds on s and H are
required only at the visit itself. -/

def low (C : ℝ) (b : ℕ) := {x : State |
  n x = cut b ∧ 0 < x 0 ∧ x 0 ≤ 4*scale b ∧ |x 1| ≤ C*x 0 ∧ x 0*h x ≤ C}

variable {C T q : ℝ} {K : Set State} {b : ℕ}

theorem low_size (hc : 1 ≤ C) (hq : 0 < q) {x : State} (hx : x ∈ low C b)
    (ht : scale b*q^2 ≤ x 0) :
    |x 2| ≤ 2*C/(scale b*q*root b) ∧ φ x ≤ 4*C*cut b/(scale b*q^2) := by
  obtain ⟨hn,hT,_,_,hh⟩ := hx
  have hb := scale_pos b
  have hw := width_pos b
  have hr := root_pos b
  have hl := cut_pos b
  have he : (x 2)^2 + φ x ≤ 4*C*cut b/(scale b*q^2) := by
    have ha : h x ≤ C/(scale b*q^2) := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_right ht (hpos x).le).trans hh
    have hu := constraint x
    rw [hn] at hu
    rw [show 4*C*cut b/(scale b*q^2) = 4*cut b*(C/(scale b*q^2)) by ring]
    linarith only [hu,mul_le_mul_of_nonneg_left ha hl.le,sq_nonneg (j x),sq_nonneg (cut b)]
  refine ⟨?_,by linarith [sq_nonneg (x 2)]⟩
  have hv : 0 < φ x := exp_pos _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,div_pow,mul_pow (scale b*q),root_sq]
  apply le_trans (b := 4*C*cut b/(scale b*q^2)) (by linarith)
  unfold cut
  field_simp
  linarith

theorem subband {x y : ℝ} (hx : 0 < x) (hy : x ≤ 4*y) :
    ∃ k : ℕ, y*((1/2:ℝ)^k)^2 ≤ x ∧ x ≤ 4*(y*((1/2:ℝ)^k)^2) := by
  have hp : 0 < y := by linarith
  obtain ⟨k,h1,h2⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < x/(4*y))
    ((div_le_one (by positivity)).mpr hy) (by norm_num : (0:ℝ)<1/4) (by norm_num)
  rw [pow_succ,lt_div_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  refine ⟨k,?_⟩
  rw [← pow_right_comm,show (1/2:ℝ)^2 = 1/4 by norm_num]
  constructor <;> linarith

theorem low_rare (hc : 1 ≤ C) : Rare (low C) := by
  refine ⟨3072*C^3,?_⟩
  intro K hK hw b
  have hr := root_pos b
  have hs := scale_pos b
  let B (k : ℕ) := scale b*((1/2:ℝ)^k)^2
  let E (k : ℕ) := {x ∈ low C b | x 0 ∈ Icc (B k) (4*B k)}
  have hh : low C b ⊆ ⋃ k, E k := by
    intro x hx
    obtain ⟨k,hk,hk'⟩ := subband hx.2.1 hx.2.2.1
    exact mem_iUnion.mpr ⟨k,hx,hk,hk'⟩
  rw [show 3072*C^3/root b = 2*(1536*C^3/root b) by ring]
  refine geometric_cover hh ?_ (by positivity)
  intro k
  let r : ℝ := (1/2:ℝ)^k
  let P := 2*C/(scale b*r*root b)
  have hp : 0 < r := by unfold r; positivity
  have hb : 0 < B k := by unfold B; positivity
  have hg : 0 < P := by unfold P; positivity
  have he : 1536*C^3/root b*(1/2:ℝ)^k = 768*C^2*B k*P := by
    change 1536*C^3/root b*r = 768*C^2*(scale b*r^2)*P
    unfold P
    field_simp; ring
  rw [he]
  refine sublevel_flux hK hw (by linarith : 0 < C) (cut_pos b) hb hg ?_
  rintro x ⟨hx,h1,h2⟩
  obtain ⟨ha,ha'⟩ := low_size hc hp hx h1
  have hl : x 3 = log (cut b) := by rw [← hx.1,n,log_exp]
  exact ⟨hl,⟨hx.2.1.le,h2⟩,hx.2.2.2.1.trans
    (by linarith only [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ C)]),ha,ha'⟩

theorem low_ae :
    ∀ᵐ x ∂volume, ∀ C : ℕ, 1 ≤ (C:ℝ) → ∀ᶠ b : ℕ in atTop, ∀ t ≥ 0, flow t x ∉ low C b := by
  apply ae_all_iff.mpr
  intro C
  by_cases hc : 1 ≤ (C:ℝ)
  · exact (low_rare hc).eventually.mono fun _ hx _ => hx
  simp [hc]

end
end Tidal.Flux
