import Tidal.Generic.Survey

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongWave
noncomputable section
open scoped NNReal

open Real Turn Flux
open scoped ENNReal
variable {C L a b t v u s d h r q T : ℝ} {o : Orbit} {x : State} {K : Set State}
  {i k m : ℕ}

def threshold (k : ℕ) := exp (-8*width k)
def slab (C L : ℝ) (k : ℕ) :=
  {x : State | State.n x = threshold k ∧ x 0 ∈ Icc 0 (L*width k) ∧
    |x 1| ≤ 4*C*(L*width k)^2 ∧ State.h x ≤ C}

theorem small (hc : 1 ≤ C) (hx : x ∈ slab C L k) :
    |x 2| ≤ 2*C*exp (-4*width k) ∧ State.φ x ≤ 4*C*threshold k := by
  have h := State.constraint x
  rw [hx.1] at h
  have hn : 0 < threshold k := exp_pos _
  have he : 0 < State.φ x := exp_pos _
  have hd := mul_le_mul_of_nonneg_right hx.2.2.2 hn.le
  have hp : (x 2)^2 + State.φ x ≤ 4*C*threshold k := by
    linarith only [h,hd,sq_nonneg (State.j x),sq_nonneg (threshold k)]
  refine ⟨?_,by linarith [sq_nonneg (x 2)]⟩
  have hc' : 0 < C := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-4*width k) = -8*width k by push_cast; ring]
  change (x 2)^2 ≤ (2*C)^2*threshold k
  linarith only [hp,he,mul_le_mul_of_nonneg_right
    (show 4*C ≤ (2*C)^2 by nlinarith) hn.le]

theorem decay (k : ℕ) : width k^3*exp (-4*width k) ≤ (1/2:ℝ)^k := by
  have hk := width_one k
  have hd : width k ≤ exp (width k) := by linarith [add_one_le_exp (width k)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hd 3)
    (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (show exp (-1) ≤ 1/2 by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])) k)
  rw [← exp_nat_mul,exp_le_exp,width]
  push_cast
  linarith

def cost (C L : ℝ) := 1536*C^3*L^3

theorem band (hK : MeasurableSet K) (hw : Wandering K)
    (hc : 1 ≤ C) (hl : 1 ≤ L) (k : ℕ) :
    volume (reaches K (slab C L k)) ≤ ENNReal.ofReal (cost C L*(1/2)^k) := by
  let B := L*width k
  have hc' : 0 < C := by linarith
  have hl' : 0 < L := by linarith
  have hb : 0 < B := mul_pos hl' (width_pos _)
  have hv : 0 < threshold k := exp_pos _
  apply le_trans (sublevel_flux hK hw (C := C*B) (by positivity) hv hb
    (P := 2*C*exp (-4*width k)) (by positivity) ?_)
  · apply ENNReal.ofReal_le_ofReal
    exact le_trans (le_of_eq (by unfold B cost; ring))
      (mul_le_mul_of_nonneg_left (decay k) (show 0 ≤ cost C L by unfold cost; positivity))
  intro x hx
  have hh := small hc hx
  obtain ⟨hn,ht,hs,_⟩ := hx
  refine ⟨by rw [← hn,State.n,log_exp],⟨ht.1,ht.2.trans (show B ≤ 4*B by linarith)⟩,
    hs.trans_eq (by unfold B; ring),hh.1,hh.2.trans_eq ?_⟩
  field_simp

def danger (C L : ℝ) (m : ℕ) := ⋃ j, slab C L (m+j)

theorem bound (hK : MeasurableSet K) (hw : Wandering K)
    (hc : 1 ≤ C) (hl : 1 ≤ L) (m : ℕ) :
    volume (reaches K (danger C L m)) ≤ ENNReal.ofReal (2*(cost C L*(1/2)^m)) := by
  have h₀ : 0 < C := by linarith
  have h₁ : 0 < L := by linarith
  refine geometric_cover (F := fun j => slab C L (m+j)) Subset.rfl
    (fun j => ?_) (by unfold cost; positivity)
  simpa only [pow_add,mul_assoc] using band hK hw hc hl (m+j)

end
end Tidal.LongWave
