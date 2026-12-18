import Tidal.Advance.Markers

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical

/-! Separation from the endpoints and decision levels of both real cuts. -/

def Apart (x : Core ℝ) (r : Polar) : Prop :=
  (S r).im = 0 → (S r).re ≠ 0 ∧ (S r).re ≠ 1 ∧ (S r).re ≠ 27/2 ∧
    ((S r).re < 0 → announces x r)

def Strict (a : Train) (j : ℕ) (δ : ℝ) : Prop :=
  ∀ t θ, t ∈ arc a j → δ ≤ |sin θ| → Apart (origin a j) (pose a.o t θ)

variable {δ : ℝ}

theorem separate (C : ℝ) (hp : 0 < δ) : ∀ᶠ w in late C, Strict w.a w.j δ := by
  apply ultra
  intro u hu
  have e := prior hu
  obtain ⟨x,m⟩ := (now e).base
  unfold Strict Apart
  refine all_real fun t => all_real fun θ => Ultrafilter.eventually_imp.mpr fun ht =>
    Ultrafilter.eventually_imp.mpr fun ha => Ultrafilter.eventually_imp.mpr fun hs => ?_
  obtain ⟨h,z,p,hb⟩ := view_with_edges e m ht hp ha
  by_cases hz : z = 0
  · filter_upwards [hb hz] with i hi
    exact ⟨hi.1.ne',hi.2.ne,(hi.2.trans (by norm_num : (1:ℝ)<27/2)).ne,
      fun h => (hi.1.not_gt h).elim⟩
  rcases p.event (v := fun _ => 0) (.of_forall fun i => by norm_num) hz hs with
    ⟨_,_,he⟩ | ⟨_,_,hr,he⟩
  · filter_upwards [he,p.signals (he.mono fun _ hi => hi.1)] with i hi hs
    exact ⟨hi.1.2.ne,(hi.1.2.trans zero_lt_one).ne,
      (hi.1.2.trans (by norm_num : (0:ℝ)<27/2)).ne,fun _ => hs⟩
  have ho := one_lt_pow₀ p.sweep.ordered (by decide : 2 ≠ 0)
  have hn := (hr.sub (Read.ofNat _ 27).half).nonzero
    (sub_ne_zero.mpr (level_gap ho p.level).symm)
  filter_upwards [he,hn] with i hi hi'
  exact ⟨(zero_lt_one.trans hi.1.2).ne',hi.1.2.ne',sub_ne_zero.mp hi',
    fun h => ((zero_lt_one.trans hi.1.2).not_gt h).elim⟩

theorem strict (C : ℝ) (hp : 0 < δ) :
    ∃ A, ∀ a : Train, Controlled a C → A ≤ a.T 0 → ∀ i, Strict a i δ := by
  obtain ⟨A,hA⟩ := threshold (separate C hp)
  exact ⟨A,fun a h ht i => hA ⟨a,i,h⟩ (ht.trans (a.time_mono.monotone (Nat.zero_le _)))⟩

end
end Tidal.Finite
