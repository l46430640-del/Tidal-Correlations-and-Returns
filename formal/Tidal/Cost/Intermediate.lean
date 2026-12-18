import Tidal.Instant.Depth

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Residue Instant Flux
open scoped Classical

/-! A logarithmic bound follows from a negligible remainder for every
intermediate scale. If it failed, take the remainder itself as height,
capped only by the available time to the next turn. -/

variable {ι : Type} {l : Filter ι} {f T : ι → ℝ}

theorem escaping (ht : Tendsto T l atTop)
    (h : ¬ ∃ K > 0, ∀ᶠ i in l, |f i| ≤ K*log (T i)) :
    ∃ u : Ultrafilter ι, ↑u ≤ l ∧ Tendsto (fun i => |f i| / log (T i)) u atTop := by
  let g i := |f i| / log (T i)
  let v := l ⊓ comap g atTop
  have : v.NeBot := by
    apply inf_neBot_iff.mpr
    intro s hs t ht'
    obtain ⟨z,hz,hsub⟩ := mem_comap.mp ht'
    obtain ⟨a,ha⟩ := mem_atTop_sets.mp hz
    by_contra he
    apply h
    refine ⟨max 1 a,by positivity,?_⟩
    filter_upwards [ht.eventually (eventually_gt_atTop 1),hs] with i hi hi'
    by_contra! hn
    have hu : max 1 a < g i := (lt_div_iff₀ (log_pos hi)).mpr hn
    exact he ⟨i,hi',hsub (ha _ ((le_max_right ..).trans hu.le))⟩
  exact ⟨.of v,(Ultrafilter.of_le v).trans inf_le_left,
    tendsto_comap.mono_left ((Ultrafilter.of_le v).trans inf_le_right)⟩

theorem logarithmic (ht : Tendsto T l atTop)
    (h : ∀ s : Scale ι, ↑s.u ≤ l → (∀ᶠ i in s.u, s.height i ≤ Xi (T i)) →
      (∃ v, Read s T v) → ∀ᶠ i in s.u, |f i| < s.height i) :
    ∃ K > 0, ∀ᶠ i in l, |f i| ≤ K*log (T i) := by
  by_contra he
  obtain ⟨u,hu,hf⟩ := escaping ht he
  have hT := ht.mono_left hu
  have ha : Tendsto (fun i => |f i|) u atTop := by
    refine (hf.atTop_mul_atTop₀ (tendsto_log_atTop.comp hT)).congr' ?_
    filter_upwards [hT.eventually (eventually_gt_atTop 1)] with i hi
    exact div_mul_cancel₀ _ (log_pos hi).ne'
  let s : Scale ι := ⟨u,fun i => min |f i| (Xi (T i)),tendsto_atTop.2 fun r =>
    ((ha.eventually (eventually_ge_atTop r)).and
      ((xi_top.comp hT).eventually (eventually_ge_atTop r))).mono fun _ a => le_min a.1 a.2⟩
  have hv : ∃ v, Read s T v := by
    apply reader
    intro b hb
    rw [Germ.abs_def]
    apply Germ.coe_le.mpr
    filter_upwards [hT.eventually (eventually_gt_atTop 1),hT.eventually (dominates 1 (1/b)),
      hf.eventually (eventually_ge_atTop (1/b))] with i hi h₁ h₂
    change |T i| ≤ exp (b*min |f i| (Xi (T i)))
    have hp := zero_lt_one.trans hi
    rw [abs_of_pos hp,← log_le_log_iff hp (exp_pos _),log_exp,← inv_mul_le_iff₀ hb]
    rw [pow_one,one_div] at h₁
    rw [one_div,le_div_iff₀ (log_pos hi)] at h₂
    exact le_min h₂ h₁
  obtain ⟨i,hi⟩ := (h s hu (.of_forall fun _ => min_le_right ..) hv).exists
  exact hi.not_ge (min_le_left ..)

end
end Tidal.Cost
