import Tidal.Projection.Quiet
import Tidal.Projection.Rapid

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

/-- A single rate for every instance, without assuming continuity of
the error or compactness of the instance space. -/
theorem uniform {P : ℕ → Type} [∀ i, Nonempty (P i)] {f : ∀ i, P i → ℝ}
    {r : ℕ → ℝ} (ht : Tendsto r atTop atTop)
    (h : ∀ u : Ultrafilter ℕ, ∀ hu : ↑u ≤ (atTop : Filter ℕ), ∀ p : ∀ i, P i,
      Read ⟨u,r,ht.mono_left hu⟩ (fun i => f i (p i)) 0) :
    ∃ a > (0:ℝ), ∀ᶠ i in atTop, ∀ q, |f i q| ≤ exp (-(a*r i)) := by
  let bad (i n : ℕ) := ∃ p, exp (-(1/(n:ℝ)*r i)) < |f i p|
  let m i := Nat.findGreatest (bad i) i
  have hx (i) : ∃ p, m i ≠ 0 → exp (-(1/(m i:ℝ)*r i)) < |f i p| := by
    by_cases he : m i = 0
    · exact ⟨Classical.arbitrary _,fun h => (h he).elim⟩
    obtain ⟨p,hp⟩ := show bad i (m i) from Nat.findGreatest_of_ne_zero rfl he
    exact ⟨p,fun _ => hp⟩
  choose p hp using hx
  obtain ⟨a,ha,he⟩ := Residue.uniform ht (f := fun i => f i (p i)) (fun u hu => h u hu p)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/a)
  have hn' := (div_pos one_pos ha).trans hn
  refine ⟨1/n,by positivity,?_⟩
  filter_upwards [he,ht.eventually (eventually_ge_atTop 0),eventually_ge_atTop n]
    with i hi h₀ hni q
  by_contra! hh
  have hm : n ≤ m i := Nat.le_findGreatest hni ⟨q,hh⟩
  have hg : 1/a < m i := hn.trans_le (Nat.cast_le.mpr hm)
  have h₁ := hn'.trans_le (Nat.cast_le.mpr hm)
  have h₂ : 1/(m i:ℝ) < a := (div_lt_iff₀ h₁).mpr (by rwa [mul_comm,← div_lt_iff₀ ha])
  exact (hp i (by exact_mod_cast h₁.ne')).not_ge
    (hi.trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h₂.le h₀))))

end
end Tidal.Projection
