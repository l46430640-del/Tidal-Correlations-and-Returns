import Tidal.Cluster.Block
import Tidal.Cluster.Prefixes
import Tidal.Cluster.Sector

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {x y T P A : ℝ} {n p k H : ℕ} {E : Set ℝ}

private theorem final_digit (hy : Point y) (hp : 0 < P) (h : 400000000*P ≤ T)
    (hu : gaussMap^[p] y < P/(2*T)) :
    400000000 ≤ digit y p ∧ T ≤ (digit y p:ℝ)*P := by
  have h₁ := one_div_lt_one_div_of_lt (hy.iter p).1.1 hu
  rw [one_div_div] at h₁
  have h₂ : 1/gaussMap^[p] y < (digit y p:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have h₃ := (div_lt_iff₀ hp).mp (h₁.trans h₂)
  constructor
  · exact_mod_cast (show (400000000:ℝ) ≤ digit y p from
      le_of_mul_le_mul_right (by linarith only [h₃,h,hp]) hp)
  linarith only [h,hp,h₃]

/-- Once the first few digits are known, the final large digit only
needs to supply the missing factor T/P. -/
theorem Room.last {u : ℕ → Bool} (r : Room A T H k) (hE : ∀ z ∈ E, Point z)
    (h : ∀ z ∈ E, Agree p x z → ¬ Hit u A T H n (p+1) z)
    (hx : Point x) (hs : Block u x n p) (hf : u (p-n) = true) (hb : Q x p/Q x n ≤ cap H k) :
    ENNReal.ofReal (1/(16*T*Q x n*Q x p)) ≤ volume (cyl x p \ cloud E (p+1)) := by
  let P := Q x p/Q x n
  let B := sector x p 0 (P/(2*T))
  let J := risk A (128*radius x n T) n H
  have hq := Q_pos x n
  have hu := Q_pos x p
  have ht := r.size
  have hp : 0 < P := div_pos hu hq
  have h₀ := r.spare hp hb
  have he : P*Q x n = Q x p := div_mul_cancel₀ _ hq.ne'
  have h₁ : ENNReal.ofReal (mesh x n/(P*T)/8) ≤ volume B := by
    refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) (sector_size x p
      (a := 0) (b := P/(2*T)) le_rfl ((div_le_iff₀ (by positivity)).mpr (by linarith))
      (by positivity))
    unfold mesh P
    field_simp
    ring
  have h₂ : volume (B ∩ J) ≤ ENNReal.ofReal (mesh x n/(P*T)/16) := by
    refine r.loss hp hb (fun _ hy => ⟨hy.1,hy.2.1.mono hs.le⟩) ?_
    rintro y ⟨hy,ha,hv⟩ z ⟨hz,hb,hw⟩
    have hh := (gain hy hz (agree ha.symm hb)).1
    rw [← same_Q ha] at hh
    have hd : |gaussMap^[p] y-gaussMap^[p] z| ≤ P/(2*T) := by
      rw [abs_le]
      constructor <;> linarith only [hv.1,hv.2,hw.1,hw.2]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
    refine (hh.trans hd).trans ?_
    unfold mesh P
    field_simp
    linarith
  have h₃ : B ⊆ (cyl x p \ cloud E (p+1)) ∪ (B ∩ J) := by
    intro y hy
    by_cases hv : y ∈ J
    · exact .inr ⟨hy,hv⟩
    obtain ⟨hy,ha,hw⟩ := hy
    left
    refine ⟨(matchAt hy).mpr ha,?_⟩
    intro hc
    obtain ⟨z,hz,hd⟩ := (prefix_mem hy).mp hc
    obtain ⟨hd',hl⟩ := final_digit hy hp h₀ hw.2
    have hh : T*Q y n ≤ Q y (p+1) := by
      refine le_trans ?_ (advance hy p).1
      rw [← same_Q (ha.mono hs.le),← same_Q ha,← he,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hl hq.le
    apply h z hz (agree ha (hd.symm.mono p.le_succ))
    apply (hs.extend hx hy ha (by rw [allowed,hf,if_pos rfl]; exact hd')).hits hy (hE z hz) hd.symm (Nat.lt_succ_of_le hs.le) ht hh
    · rw [Nat.add_sub_cancel,← same_Q ha,← same_Q (ha.mono hs.le),← he,mul_pow]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hp.le hb _).trans r.square)
        (sq_nonneg _)
    rwa [radius,mesh,← same_Q (ha.mono hs.le)]
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (mesh x n/(P*T)/16))
    ENNReal.ofReal_ne_top
  refine le_trans ?_ (h₁.trans ((measure_mono h₃).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl h₂))))
  have := positive x n
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  unfold mesh P
  field_simp
  ring

end
end Tidal.Cluster
