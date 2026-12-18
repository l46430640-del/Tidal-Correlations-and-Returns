import Tidal.Bell.Freeze

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter

variable {R J : ℕ} {A C d η β ε Z x : ℝ} {S : Set ℝ}

def crisp (R : ℕ) (β : ℝ) (J : ℕ) : Set ℝ :=
  ⋂ a ≥ J, steady R a (exp (β*a)) (exp (-2*exp (β*a)))

theorem crisp_meas (R : ℕ) (β : ℝ) (J : ℕ) : MeasurableSet (crisp R β J) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => steady_meas ..

private theorem summable_crisp (hb : 0 < β) :
    Summable (fun a : ℕ => exp (exp (β*a))*exp (-2*exp (β*a))) := by
  refine Summable.of_nonneg_of_le (fun a => (mul_pos (exp_pos _) (exp_pos _)).le) ?_
    (exp_summable hb)
  intro a
  rw [← exp_add,exp_le_exp]
  linarith only [add_one_le_exp (β*a)]

theorem eventually_crisp (hR : 1 < R) (hb : 0 < β) :
    ∀ᵐ x ∂phase, ∀ᶠ J in atTop, x ∈ crisp R β J := by
  have hu := avoid hR (fun a => exp (β*a)) (fun a => exp (-2*exp (β*a)))
    (fun _ => (exp_pos _).le) (fun _ => ⟨(exp_pos _).le,exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (exp_pos _).le)⟩) (summable_crisp hb)
  filter_upwards [hu] with x hx
  obtain ⟨a,ha⟩ := eventually_atTop.mp hx
  exact eventually_atTop.mpr ⟨a,fun _ h => mem_iInter₂.mpr fun b hb => ha b (h.trans hb)⟩

def Faithful (R : ℕ) (A C d B η β x : ℝ) (a : ℕ) :=
  ∀ t, Alert.Value A C d B η x a t → ∀ Z ≤ exp (β*a), ∀ j ≤ Grid.places R Z,
    Grid.display R j t = Grid.display R j (gaussMap^[a] x)

/-- All admissible reports agree to exponentially many places, even
when the observer and the reading time are changed at every mark. -/
theorem faithful (hR : 1 < R) (A C : ℝ) (hd : 0 < d) (B : ℝ) (hη : 0 < η)
    (hb : β < h) (hs : Watch.Regular S) (J : ℕ) :
    ∀ᶠ a in atTop, ∀ x ∈ S ∩ crisp R β J, Faithful R A C d B η β x a := by
  obtain ⟨v,hv,hv'⟩ := exists_between hb
  obtain ⟨c,hc,L,hl⟩ := Sensor.accuracy A C hd hη B hs hv'
  have ht : Tendsto (fun a : ℕ => exp ((v-β)*a)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hv))
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop L,
    ht.eventually (eventually_ge_atTop (2/c))] with a ha h₁ he x hx
  rintro _ ⟨g,b,N,⟨hr,hu⟩,hN,rfl⟩ Z hz
  refine unchanged hR (mem_iInter₂.mp hx.2 a ha) hz ?_
  rw [abs_sub_comm]
  apply (hl hx.1 hr hu _ h₁ N hN).trans
  rw [exp_le_exp]
  rw [sub_mul,exp_sub,div_le_div_iff₀ hc (exp_pos _)] at he
  linarith only [he]

theorem Tracked.ideal {X : ℝ → ℂ} {i : ℕ → Scan.Cut} {n : ℕ}
    (hx : Tracked A C d x X i) (hf : ∀ a ≥ J, Faithful R A C d 0 1 1 x a)
    (he : J ≤ 2*log (m ε)) (hz : Z ≤ 4*log (m ε)) :
    Tape.signal R n ε Z X i = Tape.target R n ε Z x := by
  unfold Tape.signal Tape.target
  rw [hx.bits,hx.lengths]
  congr 1
  funext a j
  unfold Tape.codes
  split
  next ha =>
    refine hf a (Nat.cast_le.mp (he.trans ha)) _ (hx.samples _) Z ?_ _
      (Nat.le_of_lt_succ j.isLt)
    rw [one_mul]
    have h₂ := add_one_le_exp ((a.val:ℝ)/2)
    have h₃ : 2*(a.val:ℝ) ≤ exp a.val := by
      rw [show exp a.val = exp ((a.val:ℝ)/2)^2 by rw [sq,← exp_add,add_halves]]
      nlinarith only [h₂,sq_nonneg (exp ((a.val:ℝ)/2)-2)]
    linarith only [hz,ha,h₃]
  rfl

end
end Tidal.Bell
