import Tidal.LongWave.Entry

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongWave
noncomputable section
open scoped NNReal

open Real Turn Flux
open scoped ENNReal
variable {C L a b t v u s d h r q T : ℝ} {o : Orbit} {x : State} {K : Set State}
  {i k m : ℕ}
variable {δ : ℝ} {y z : State}
open Reduced Landing Horizon Quadrature
variable {g : World} {A B c θ κ P : ℝ} {R V : ℝ → ℝ}

def upper (A b : ℝ) (t : ℝ) := exp (-(t+A)/2)/b

theorem upper_left (hb : 0 < b) (A : ℝ) :
    Remaining (fun t => 2*upper A b t) (upper A b) := by
  refine ⟨fun t => div_pos (exp_pos _) hb,fun t => ?_,?_⟩
  · have hh := (((((hasDerivAt_id' t).add_const A).neg).div_const 2).exp.div_const b).const_mul 2
    apply hh.congr_deriv
    simp only [upper,Pi.neg_apply]
    ring
  have ht : Tendsto (fun t => -(t+A)/2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop A tendsto_id)).atBot_div_const two_pos
  simpa [upper] using! (((tendsto_exp_atBot.comp ht).div_const b).const_mul 2)

theorem smaller (hr : Remaining R V) (hb : 0 < b) (h : ∀ t ≥ A, V t ≤ upper A b t) :
    R A ≤ 2*exp (-A)/b := by
  have hh := upper_left hb A
  have he := ge_of_tendsto (hr.limit.sub hh.limit)
    ((eventually_ge_atTop A).mono (fun t ht => show R A-2*upper A b A ≤ R t-2*upper A b t by
      have hd := deriv_compare (f := fun s => 2*upper A b s) (g := R) ht
        fun s hs => ⟨_,_,hh.deriv s,hr.deriv s,neg_le_neg (h _ hs.1)⟩
      linarith))
  rw [upper,show -(A+A)/2 = -A by ring,← mul_div_assoc] at he
  linarith

theorem Entry.speed (e : Entry o a b C) (hg : Radial o κ c θ P g)
    (ht : clock o κ o.a ≤ t) : rays g t ≤ upper (clock o κ o.a) b t := by
  obtain ⟨s,hs,rfl⟩ := time_after le_rfl ht
  rw [rays,hg.light hs,upper,div_le_div_iff₀ (o.npos hs) e.density]
  apply le_trans _ (mul_le_mul_of_nonneg_left (e.slow hs) (exp_pos _).le)
  rw [mul_left_comm,← exp_add,mul_comm _ b]
  apply le_of_eq
  congr 2
  unfold clock
  ring

/-- A common exponential envelope in physical time, with no dependence
on the wavelength of the selected orbit. -/
theorem budget (e : Entry o a b C) (hs : Generic.Survey o d) (hg : Radial o κ c θ P g) :
    ∃ R, Remaining R (rays g) ∧ R (clock o κ o.a) ≤ 2*exp (-clock o κ o.a)/b := by
  obtain ⟨R,hr⟩ := hg.travel (Exposure.regular hs)
  exact ⟨R,hr,smaller hr e.density fun _ ht => e.speed hg ht⟩

end
end Tidal.LongWave
