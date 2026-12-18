import Tidal.Spelling.Peak

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Fresh (spell)
open scoped ENNReal Classical
open Mixing Fluctuation Subsequence

private theorem flip (u : ℕ → Bool) (n : ℕ) :
    let A := spell u (n+1)
    3/5*γ.real A ≤ γ.real {x | bit x = !(u 0) ∧ gaussMap x ∈ A} := by
  let A := spell u (n+1)
  let b := !(u 0)
  have ha := Fresh.measurable_spell u (n+1)
  let f := A.indicator fun _ => (1:ℝ)
  have hm : Measurable f := measurable_const.indicator ha
  have hu (x : ℝ) : f x ∈ I := by by_cases hx : x ∈ A <;> simp [f,hx,I]
  have he (x : ℝ) : flag b x * f (gaussMap x) =
      {x | bit x = b ∧ gaussMap x ∈ A}.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : gaussMap x ∈ A <;> simp [flag,f,indicator,hx]
  have hh : MeasurableSet {x | bit x = b ∧ gaussMap x ∈ A} :=
    (measurableSet_eq_fun mbit measurable_const).inter (measurable_gaussMap ha)
  have hc : Consistent f := by
    intro x y h
    simp [f,A,indicator,Fresh.alike u (n+1) x y h]
  have hp (x : ℝ) : 3/5 * f x ≤ odds b x * f x := by
    by_cases hx : x ∈ A
    · have hb : bit x = u 0 := hx 0 (by omega)
      apply mul_le_mul_of_nonneg_right _ (hu x).1
      rw [odds,if_neg (by rw [hb]; simp [b])]
      exact (flipRate_bounds _ _).1
    simp [f,hx]
  have hl := integral_mono ((bounded (μ := γ) hm hu).const_mul (3/5:ℝ))
    (bounded ((m_odds b).mul hm) (fun y => show odds b y * f y ∈ I from
      ⟨mul_nonneg (odds_mem _ _).1 (hu y).1,mul_le_one₀ (odds_mem _ _).2 (hu y).1 (hu y).2⟩))
    hp
  simp only [Pi.mul_apply] at hl
  rw [integral_const_mul,← given_bits b hm hu hc] at hl
  simp_rw [he] at hl
  unfold f at hl
  rwa [integral_indicator hh,setIntegral_const,smul_eq_mul,mul_one,
    integral_indicator ha,setIntegral_const,smul_eq_mul,mul_one] at hl

theorem upper_step (u : ℕ → Bool) (n : ℕ) (hn : 0 < n) :
    γ.real (spell u (n+1)) ≤
      (if u 0 = u 1 then 2/5 else 13/20)*γ.real (spell (fun i => u (i+1)) n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let v (i) := u (i+1)
  let A := spell v (n+1)
  let B (b : Bool) := {x | bit x = b ∧ gaussMap x ∈ A}
  have ha : MeasurableSet A := Fresh.measurable_spell _ _
  have hb (b) : MeasurableSet (B b) :=
    (measurableSet_eq_fun mbit measurable_const).inter (measurable_gaussMap ha)
  have h (b) : 7/20 * γ.real A ≤ γ.real (B b) :=
    Subsequence.repeat_chance A ha b (Fresh.alike _ _)
  have hd : Disjoint (B (u 0)) (B (!u 0)) :=
    disjoint_left.mpr fun x hx hy => by
      have hne : ∀ b : Bool, b ≠ !b := by decide
      exact hne _ (hx.1.symm.trans hy.1)
  have he : B (u 0) ∪ B (!u 0) = gaussMap ⁻¹' A := by
    ext x
    cases u 0 <;> cases ht : bit x <;> simp [B,ht]
  have hs : γ.real (B (u 0)) + γ.real (B (!u 0)) = γ.real A := by
    rw [← measureReal_union hd (hb _),he,measureReal_def,
      measurePreserving_gaussMap.measure_preimage ha.nullMeasurableSet]
    rfl
  rw [Fresh.cons]
  change γ.real (B (u 0)) ≤ _*γ.real A
  split
  next hu =>
    have ht : 3/5*γ.real A ≤ γ.real (B (!u 0)) := by
      rw [hu]
      exact flip v n
    linarith only [hs,ht]
  linarith only [hs,h (!u 0)]

def head (u : ℕ → Bool) : ℝ := if u 0 then 2 else 13/10

/-- A second one follows either directly, at cost at most 2/5, or
after at least two transitions of probability at most 13/20 each. -/
theorem by_ones (u : ℕ → Bool) (n : ℕ) :
    γ.real (spell u n) ≤ head u * ((13/20:ℝ)^2)^tally u n := by
  induction n generalizing u with
  | zero => cases he : u 0 <;> norm_num [spell,head,tally,he]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      refine (Fresh.spell_mass _ _).2.trans ?_
      rw [tally_next]
      cases he : u 0 <;> norm_num [tally,head,he]
    let v (i) := u (i+1)
    have hv := ih v
    refine (upper_step u n (by omega)).trans ((mul_le_mul_of_nonneg_left hv
      (by split <;> norm_num)).trans ?_)
    have he : tally u (n+1) = (if u 0 then 1 else 0)+tally v n := by
      rw [Nat.add_comm,tally_add,tally_next]
      simp [v,tally,Nat.add_comm]
    rw [he,pow_add,← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    cases h₀ : u 0 <;> cases h₁ : u 1 <;> norm_num [head,v,h₀,h₁]

theorem frequent (u : ℕ → Bool) (hu : ∀ i, u i = !(u (i+1))) (n : ℕ) :
    (3/5:ℝ)^n/2 ≤ γ.real (spell u n) := by
  induction n generalizing u with
  | zero => norm_num [spell]
  | succ n ih =>
    rcases n with _|n
    · exact le_trans (by norm_num) (Fresh.spell_mass u 1).1
    let v (i) := u (i+1)
    rw [Fresh.cons,hu 0,pow_succ',mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (ih v (fun i => hu _)) (by norm_num)).trans (flip v n)

theorem sharp_bounds (k : ℕ) :
    peak k ∈ Icc (((3/5:ℝ)^2)^k/4) (4*((13/20:ℝ)^2)^k) := by
  constructor
  · refine le_trans ?_ (below (alternating_tally k))
    have h := frequent alternating (fun i => by
      by_cases h : i%2 = 0
      · simp [alternating,h,show (i+1)%2 ≠ 0 by omega]
      simp [alternating,h,show (i+1)%2 = 0 by omega]) (2*k)
    have hi := (gauss (spell alternating (2*k))).2
    rw [pow_mul] at h
    unfold mass
    linarith only [h,hi]
  obtain ⟨u,n,_,ht,_,he⟩ := winner k
  rw [← he]
  refine (gauss _).1.trans ?_
  have hh := by_ones u n
  rw [ht] at hh
  have hh' : head u ≤ 2 := by unfold head; split <;> norm_num
  linarith only [hh,mul_le_mul_of_nonneg_right hh'
    (show 0 ≤ ((13/20:ℝ)^2)^k by positivity)]

end
end Tidal.Spelling
