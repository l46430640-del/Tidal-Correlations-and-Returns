import Tidal.Bell.Menu
import Tidal.Bell.Before
import Tidal.Bell.OffGrid

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy
open scoped ENNReal Classical
open Letter
open Resolution (count count_gt)

variable {R a J : ℕ} {A C d x y Z : ℝ} {p : ℕ → ℝ}
  {X Y : ℝ → ℂ} {i j : ℕ → Scan.Cut}

private theorem decay : ∀ᶠ a in atTop, (1/2:ℝ)^a ≤ 1/(count a)^6 := by
  have ht : Tendsto count atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  have hp : 0 < log 2 := log_pos one_lt_two
  filter_upwards [ht.eventually (Selection.log_dominated 1 (12/log 2)),
    eventually_ge_atTop 4] with a he ha
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hp] at he
  have hu : count a ≤ 2*a := by
    unfold count
    push_cast
    linarith only [show (4:ℝ) ≤ a by exact_mod_cast ha]
  have h₀ := zero_lt_one.trans (count_gt a)
  rw [div_pow,one_pow,one_div_le_one_div (by positivity) (by positivity)]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat]
  linarith only [he,mul_le_mul_of_nonneg_right hu hp.le]

def Locked (R : ℕ) (p : ℕ → ℝ) (A C d x : ℝ) (J : ℕ) :=
  ∀ a ≥ J, ∀ y, |gaussMap^[a] x-gaussMap^[a] y| ≤ (1/2:ℝ)^a →
    ∀ r, Alert.Value A C d 0 1 y a r →
      shown R (Grid.places R (p a)) r = shown R (Grid.places R (p a)) (gaussMap^[a] x)

def sheltered (R J : ℕ) : Set ℝ :=
  ⋂ a ≥ J, steady R a (3*log (count a)) (width a)

theorem sheltered_meas (R J : ℕ) : MeasurableSet (sheltered R J) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => steady_meas ..

theorem eventually_sheltered (hR : 1 < R) :
    ∀ᵐ x ∂phase, ∀ᶠ J in atTop, x ∈ sheltered R J := by
  filter_upwards [off_grid hR] with x hx
  obtain ⟨a,ha⟩ := eventually_atTop.mp hx
  exact eventually_atTop.mpr ⟨a,fun _ h => mem_iInter₂.mpr fun b hb => ha b (h.trans hb)⟩

theorem lock (hR : 1 < R) (A C : ℝ) (hd : 0 < d)
    (hp : ∀ᶠ a in atTop, p a ≤ 3*log (count a)) :
    ∀ᶠ J in atTop, ∀ x ∈ sheltered R J, Locked R p A C d x J := by
  obtain ⟨K,hK⟩ := accurate A C hd one_pos 0 (by decide : 0 < 6)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hp.and (decay.and (eventually_ge_atTop K)))
  filter_upwards [eventually_ge_atTop L] with J hJ x hx a hj y hy r hr
  obtain ⟨hp,he,ha⟩ := hL a (hJ.trans hj)
  have hv := mem_iInter₂.mp hx a hj
  have ht := hK _ ha _ _ hr
  have hc : (2:ℝ) ≤ count a := by unfold count; push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
  have hb : 1/count a^6+1/count a^6 ≤ width a := by
    have h₀ : 0 < count a := by linarith only [hc]
    unfold width
    field_simp
    linarith only [hc]
  have hm := ((abs_sub_le (gaussMap^[a] x) (gaussMap^[a] y) r).trans
    (add_le_add (hy.trans he) ((abs_sub_comm ..).trans_le ht))).trans hb
  exact funext fun j => unchanged hR hv hp hm _ (Nat.le_of_lt_succ j.isLt)

/-- After a finite prefix, the common lengths alone fix the
pre-calibration displays, independently of both launches. -/
theorem freeze (hR : 1 < R) (A C : ℝ) (hd : 0 < d) :
    ∀ᵐ x ∂phase, ∀ p : ℕ → ℝ, (∀ᶠ a in atTop, p a ≤ 3*log (count a)) →
      ∃ J, Locked R p A C d x J := by
  filter_upwards [eventually_sheltered hR] with x hx p hp
  obtain ⟨J,hJ,h⟩ := ((lock hR A C hd hp).and hx).exists
  exact ⟨J,hJ x h⟩

def fixed (R : ℕ) (p : ℕ → ℝ) (P : LocalRule) (x : ℝ) (a : ℕ) :=
  let F := panel x a (shown R (Grid.places R (p a)) (gaussMap^[a] x))
  P a _ F F

theorem Locked.same (h : Locked R p A C d x J)
    (hx : Tracked A C d x X i) (hy : Tracked A C d y Y j)
    (he : Before x y Z) (ha : (a:ℝ) < Z) (hj : J ≤ a) (P : LocalRule) :
    current R p P X Y i j a = fixed R p P x a := by
  obtain ⟨he,hv⟩ := he a ha
  rw [hx.pair hy he,h a hj y hv _ (hy.samples a),
    h a hj x (by rw [sub_self,abs_zero]; positivity) _ (hx.samples a)]
  rfl

end
end Tidal.Bell
