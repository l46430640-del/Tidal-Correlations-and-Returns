import Tidal.Flux.Bands

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! Rectangular estimates in the four tangential coordinates. -/

def rect (x X y Y z Z w W : ℝ) : Set Screen := Icc ![x,y,z,w] ![X,Y,Z,W]

variable {x X y Y z Z w W v c : ℝ} {u : Screen} {K E : Set State}

theorem mem_rect (h1 : u 0 ∈ Icc x X) (h2 : u 1 ∈ Icc y Y)
    (h3 : u 2 ∈ Icc z Z) (h4 : u 3 ∈ Icc w W) : u ∈ rect x X y Y z Z w W := by
  constructor <;> intro j <;> fin_cases j
  · exact h1.1
  · exact h2.1
  · exact h3.1
  · exact h4.1
  · exact h1.2
  · exact h2.2
  · exact h3.2
  · exact h4.2

theorem vol_rect (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) (_hw : w ≤ W) :
    volume (rect x X y Y z Z w W) = ENNReal.ofReal ((X-x)*(Y-y)*(Z-z)*(W-w)) := by
  have := sub_nonneg.mpr hx
  have := sub_nonneg.mpr hy
  have := sub_nonneg.mpr hz
  unfold rect
  rw [Real.volume_Icc_pi,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  simp [Fin.prod_univ_succ,mul_assoc]

theorem flux_rect (hK : MeasurableSet K) (hw : Wandering K) {i : Fin 5}
    (hv : 0 < v) (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) (hu : w ≤ W)
    (h : ∀ p ∈ E, p i = c ∧ |field p i| < v ∧ erase i p ∈ rect x X y Y z Z w W) :
    volume (reaches K E) ≤ ENNReal.ofReal (2*v*((X-x)*(Y-y)*(Z-z)*(W-w))) := by
  rw [ENNReal.ofReal_mul (by positivity),← vol_rect hx hy hz hu]
  refine le_trans (measure_mono ?_) (flux (i := i) (c := c) hK hw hv)
  rintro p ⟨hp,t,ht,he⟩
  exact ⟨hp,t,ht,h _ he⟩

theorem geometric_cover {F : ℕ → Set State} (hh : E ⊆ ⋃ k, F k)
    (h : ∀ k, volume (reaches K (F k)) ≤ ENNReal.ofReal (c*(1/2)^k)) (hc : 0 ≤ c) :
    volume (reaches K E) ≤ ENNReal.ofReal (2*c) := by
  have hs : reaches K E ⊆ ⋃ k, reaches K (F k) := by
    rintro p ⟨hp,t,ht,he⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hh he)
    exact mem_iUnion.mpr ⟨k,hp,t,ht,hk⟩
  refine (measure_mono hs).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h).trans ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c),tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem sublevel_flux (hK : MeasurableSet K) (hw : Wandering K)
    {C Z B P : ℝ} (hc : 0 < C) (hz : 0 < Z) (hb : 0 < B) (hp : 0 < P)
    (h : ∀ x ∈ E, x 3 = log Z ∧ x 0 ∈ Icc 0 (4*B) ∧
      |x 1| ≤ 4*C*B ∧ |x 2| ≤ P ∧ φ x ≤ 4*C*Z/B) :
    volume (reaches K E) ≤ ENNReal.ofReal (768*C^2*B*P) := by
  let a := log (4*C*Z/B)
  let F (k : ℕ) := {x ∈ E | x 4 ∈ Icc (a-k-1) (a-k)}
  have hh : E ⊆ ⋃ k, F k := by
    intro x hx
    have he : x 4 ≤ a := by
      rw [← exp_le_exp,show exp a = 4*C*Z/B from exp_log (by positivity)]
      exact (h _ hx).2.2.2.2
    exact mem_iUnion.mpr ⟨⌊a-x 4⌋₊,hx,by
      constructor <;> linarith [Nat.floor_le (sub_nonneg.mpr he),Nat.lt_floor_add_one (a-x 4)]⟩
  rw [show 768*C^2*B*P = 2*(384*C^2*B*P) by ring]
  refine geometric_cover hh ?_ (by positivity)
  intro k
  have hq : 0 < (1/2:ℝ)^k := by positivity
  have hv : 0 < 3*C/B*(1/2:ℝ)^k := by positivity
  have he : 384*C^2*B*P*(1/2:ℝ)^k = 2*(3*C/B*(1/2:ℝ)^k)*
      ((4*B-0)*(4*C*B-(-(4*C*B)))*(P-(-P))*(a-k-(a-k-1))) := by
    field_simp; ring
  rw [he]
  refine flux_rect (i := 3) (c := log Z) hK hw hv (by positivity)
    (by linarith [show 0 < 4*C*B by positivity]) (by linarith) (by linarith) ?_
  rintro x ⟨hx,hk⟩
  obtain ⟨hl,ht,hs,hm,_⟩ := h x hx
  refine ⟨hl,?_,mem_rect ht (abs_le.mp hs) (abs_le.mp hm) hk⟩
  have hn : n x = Z := by rw [n,hl,exp_log hz]
  have hu : φ x ≤ (4*C*Z/B)*(1/2:ℝ)^k := by
    have hh := exp_le_exp.mpr hk.2
    rw [exp_sub,show exp a = 4*C*Z/B from exp_log (by positivity),
      div_eq_mul_inv,← exp_neg] at hh
    have hl' : exp (-1) ≤ 1/2 := by
      rw [exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [← exp_nat_mul,mul_neg_one] using pow_le_pow_left₀ (exp_pos _).le hl' k
  change |-φ x/(2*n x)| < _
  rw [hn,abs_div,abs_neg,abs_of_pos (by unfold φ; positivity : 0 < φ x),
    abs_of_pos (by positivity : 0 < 2*Z),div_lt_iff₀ (by positivity)]
  apply hu.trans_lt
  field_simp
  norm_num

end
end Tidal.Flux
