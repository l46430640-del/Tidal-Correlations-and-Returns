import Tidal.Bell.Affordable
import Tidal.Bell.Recover

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter

variable {ε Z x y z A C d : ℝ} {a n R : ℕ} {p : ℕ → ℝ}
  {X : ℝ → ℂ} {i : ℕ → Scan.Cut}

def extension (L : Fin n → ℕ) :=
  if h : ∃ x, Point x ∧ ∀ a, L a = digit x a then h.choose else 0

private theorem extends_lengths (hx : Point x) {L : Fin n → ℕ} (he : ∀ a, L a = digit x a) :
    Point (extension L) ∧ Agree n x (extension L) := by
  have h : ∃ y, Point y ∧ ∀ a, L a = digit y a := ⟨_,hx,he⟩
  rw [extension,dif_pos h]
  exact ⟨h.choose_spec.1,fun a ha => Subtype.ext (congrArg (max 1)
    ((he ⟨a,ha⟩).symm.trans (h.choose_spec.2 ⟨a,ha⟩)))⟩

private theorem close (hx : Point x) (hy : Point y) (ha : Agree n x y)
    (ht : 10*a ≤ n) : |gaussMap^[a] x-gaussMap^[a] y| ≤ exp (-5*a) := by
  refine ((Watch.diameter (hx.iter _) (hy.iter _)
    (ha.shift (show a+9*a ≤ n by omega))).trans (Grid.decay ..)).trans ?_
  rw [div_pow,one_pow,one_div,← exp_log (by positivity : 0 < (2:ℝ)^(9*a)),← exp_neg,
    log_pow,Nat.cast_mul,Nat.cast_ofNat,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) a)]

def reconstruct (ε Z : ℝ) (X : Archive R p n) : Tape n (Grid.places R Z) :=
  ⟨X.bits,X.lengths,fun a j =>
    if 2*log (m ε) ≤ a.val then
      if he : j.val ≤ Grid.places R (p a.val) then
        X.numbers a ⟨j.val,Nat.lt_succ_of_le he⟩
      else Grid.display R j.val (gaussMap^[a.val] (extension X.lengths))
    else 0⟩

def Fine (R : ℕ) (x ε : ℝ) :=
  ∀ a : ℕ, 2*log (m ε) ≤ a → 1 ≤ (a:ℝ) ∧ x ∈ steady R a (2*a) (exp (-4*a))

theorem fine (hR : 1 < R) : ∀ᵐ x ∂phase, ∀ᶠ ε in 𝓝[>] 0, Fine R x ε := by
  filter_upwards [fine_grid hR] with x hx
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hx
  have ht := (tendsto_log_atTop.comp m_top).const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (eventually_ge_atTop (J:ℝ)),
    ht.eventually (eventually_ge_atTop 1)] with ε he hf a ha
  exact ⟨hf.trans ha,hJ a (Nat.cast_le.mp (he.trans ha))⟩

private theorem close_enough (ha : 1 ≤ (a:ℝ)) :
    exp (-5*a)+exp (-5*a) ≤ exp (-4*a) := by
  rw [← two_mul,show (2:ℝ) = exp (log 2) from (exp_log two_pos).symm,← exp_add,exp_le_exp]
  linarith only [ha,log_two_lt_d9]

/-- Recover the high precision history from the history priced by
the round. Missing places come from the completed lengths. -/
theorem reconstruct_eq (hR : 1 < R) (hx : Point x) (hy : Point y) (hxy : Agree n x y)
    (hf : Fine R x ε) (hz : Z ≤ 4*log (m ε)) (hp : Affordable p ε Z n)
    (h : Tracked A C d y X i) (he : ∀ a : ℕ, 2*log (m ε) ≤ a →
      Watch.Sampled y ε a (Scan.phase X a)) :
    reconstruct ε Z (archive R p n X i) = Tape.signal R n ε Z X i := by
  let H := archive R p n X i
  obtain ⟨hu,hv⟩ := extends_lengths (L := H.lengths) hy (fun j => congrFun h.lengths j)
  unfold reconstruct Tape.signal
  congr 1
  funext a j
  unfold Tape.codes
  split
  case isFalse => rfl
  next ha =>
    split
    case isTrue => rfl
    next hb =>
      have h₁ : p a.val < Z := by
        by_contra! hk
        have hl : 0 < log R := log_pos (by exact_mod_cast hR)
        exact hb ((Nat.le_of_lt_succ j.isLt).trans
          (Nat.ceil_mono (div_le_div_of_nonneg_right hk hl.le)))
      obtain ⟨ht,hm⟩ := (hp a (Nat.le_of_lt_succ a.isLt) ha).resolve_left h₁.not_ge
      obtain ⟨h₂,h₃⟩ := hf a ha
      have h₄ : Z ≤ 2*a.val := by linarith only [hz,ha]
      have hu' := close hx hu (fun i hi => (hxy i hi).trans (hv i hi)) ht
      have hv' := (he a ha).trans (exp_le_exp.mpr (show -(2*m ε) ≤ -5*a.val by linarith only [hm]))
      have hs := close_enough h₂
      have hj := Nat.le_of_lt_succ j.isLt
      exact (unchanged hR h₃ h₄ (hu'.trans ((le_add_of_nonneg_right (exp_pos _).le).trans hs))
        _ hj).trans (unchanged hR h₃ h₄ ((abs_sub_le _ _ _).trans (add_le_add
          (close hx hy hxy ht) ((abs_sub_comm ..).trans_le hv')) |>.trans hs) _ hj).symm

end
end Tidal.Bell
