import Tidal.Spelling.Branches

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Fresh (spell)
open scoped ENNReal Classical

variable {B : Set ℝ}

theorem mono {A B : Set ℝ} (h : ∀ᵐ x ∂phase, x ∈ A → x ∈ B) :
    phase.real A ≤ phase.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem gauss (A : Set ℝ) :
    phase.real A ≤ 2*gaussMeasure.real A ∧ gaussMeasure.real A ≤ 2*phase.real A := by
  have h₁ := equivalent.1 A
  have h₂ := equivalent.2 A
  rw [Measure.smul_apply,smul_eq_mul] at h₁ h₂
  have h₁ := ENNReal.toReal_mono (by finiteness) h₁
  have h₂ := ENNReal.toReal_mono (by finiteness) h₂
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using And.intro h₁ h₂

def mass (u : ℕ → Bool) (k : ℕ) := phase.real (spell u k)

theorem mass_bounds (u : ℕ → Bool) (k : ℕ) :
    mass u k ∈ Icc ((7/20:ℝ)^k/2) (2*(13/20:ℝ)^k) := by
  obtain ⟨h₁,h₂⟩ := Fresh.spell_mass u k
  obtain ⟨ha,hb⟩ := gauss (spell u k)
  unfold mass
  change (7/20:ℝ)^k ≤ gaussMeasure.real (spell u k) at h₁
  change gaussMeasure.real (spell u k) ≤ _ at h₂
  constructor <;> linarith only [h₁,h₂,ha,hb]

theorem positive (u : ℕ → Bool) (k : ℕ) : 0 < mass u k :=
  lt_of_lt_of_le (by positivity) (mass_bounds u k).1

theorem ceiling (u : ℕ → Bool) (k : ℕ) : mass u k ≤ 1 :=
  (measureReal_mono (μ := phase) (subset_univ _)).trans_eq (by simp)

private theorem pre (h : MeasurableSet B) : phase.real (gaussMap ⁻¹' B) ≤ 4*phase.real B := by
  have h₀ := (gauss (gaussMap ⁻¹' B)).1
  have he : gaussMeasure.real (gaussMap ⁻¹' B) = gaussMeasure.real B := by
    rw [measureReal_def,measurePreserving_gaussMap.measure_preimage h.nullMeasurableSet]
    rfl
  rw [he] at h₀
  linarith only [h₀,(gauss B).2]

private theorem single (h : MeasurableSet B) (b : Bool) :
    phase.real B/24 ≤ phase.real ({x | bit x = b} ∩ gaussMap ⁻¹' B) := by
  cases b
  · refine (one h).trans (measureReal_mono (inter_subset_inter_left _ ?_))
    intro x hx
    exact decide_eq_false (show ¬x < median by linarith only [hx.1,Streak.center.2])
  refine (three h).trans (measureReal_mono (inter_subset_inter_left _ ?_))
  intro x hx
  exact decide_eq_true (show x < median by linarith only [hx.2,Streak.center.1])

/-- Fixing the last bit in addition to all preceding digits determines
the whole word. Its conditional probability therefore costs a single
constant, independent of the length of the word. -/
private theorem both (u : ℕ → Bool) (n : ℕ) (h : MeasurableSet B) :
    let E := Cluster.cloud {x | Base x ∧ x ∈ spell u (n+1)} n
    phase.real (spell u (n+1) ∩ gaussMap^[n+1] ⁻¹' B) ∈
      Icc (phase.real E*phase.real B/48) (8*phase.real E*phase.real B) := by
  let S := {x | Base x ∧ x ∈ spell u (n+1)}
  let E := Cluster.cloud S n
  let A := {x | bit x = u n} ∩ gaussMap ⁻¹' B
  have hm := measurable_gaussMap h
  have ha : MeasurableSet A := (measurableSet_eq_fun mbit measurable_const).inter hm
  have he : 0 ≤ phase.real E := measureReal_nonneg
  constructor
  · have hh := (cloud S n ha).1
    refine le_trans ?_ (hh.trans (mono ?_))
    · change phase.real E * _ / 48 ≤ 1/2*phase.real E*phase.real A
      linarith only [mul_le_mul_of_nonneg_left (show phase.real B/24 ≤ phase.real A from
        single h (u n)) he]
    filter_upwards [base_ae] with y hy hy'
    obtain ⟨x,⟨hx,hx'⟩,hxy⟩ := (Cluster.prefix_mem hy.typical.1).mp hy'.1
    have hi := Rival.History.of_last hx hy hxy ((hx' n (by omega)).trans hy'.2.1.symm)
    refine ⟨fun i h => (hi.2 i (by omega)).symm.trans (hx' i h),?_⟩
    rw [mem_preimage,Function.iterate_succ_apply']
    exact hy'.2.2
  refine le_trans (mono ?_) ((cloud S n hm).2.trans ?_)
  · filter_upwards [base_ae] with x hx hh
    refine ⟨Cluster.label_mem (E := S) (x := x) ⟨hx,hh.1⟩ n (hx.typical.1.mem _),?_⟩
    have h := hh.2
    rwa [mem_preimage,Function.iterate_succ_apply'] at h
  change 2*phase.real E*_ ≤ 8*phase.real E*phase.real B
  linarith only [mul_le_mul_of_nonneg_left (pre h) he]

theorem product (u : ℕ → Bool) (n : ℕ) (h : MeasurableSet B) :
    phase.real (spell u n ∩ gaussMap^[n] ⁻¹' B) ∈
      Icc (mass u n*phase.real B/48) (384*mass u n*phase.real B) := by
  have hb : 0 ≤ phase.real B := measureReal_nonneg
  cases n with
  | zero =>
    simp only [mass,show spell u 0 = univ by ext; simp [spell],
      Function.iterate_zero,preimage_id,univ_inter]
    rw [show phase.real univ = 1 by simp]
    constructor <;> linarith
  | succ n =>
    let S := {x | Base x ∧ x ∈ spell u (n+1)}
    let E := Cluster.cloud S n
    have he : mass u (n+1) ≤ phase.real E := by
      apply mono
      filter_upwards [base_ae] with x hx hi
      exact Cluster.label_mem (E := S) (x := x) ⟨hx,hi⟩ n (hx.typical.1.mem _)
    have hg : phase.real E ≤ 48*mass u (n+1) := by
      have hi : phase.real E * phase.real univ / 48 ≤
          phase.real (spell u (n+1) ∩ gaussMap^[n+1] ⁻¹' univ) :=
        (both u n MeasurableSet.univ).1
      rw [preimage_univ,inter_univ,show phase.real univ = 1 by simp,mul_one] at hi
      unfold mass
      linarith only [hi]
    obtain ⟨ha,hc⟩ := both u n h
    constructor
    · exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hb)
        (by norm_num)) ha
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ hb)
    change 8*phase.real E ≤ _
    linarith only [hg]

end
end Tidal.Spelling
