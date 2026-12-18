import Tidal.Pulse.Ends

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! The conclusions hold on every sufficiently late sweep. The
threshold is independent of initial data, of the label on a closed
arc and of the observer's motion. -/

structure Mark (C : ℝ) where
  a : Train
  j : ℕ
  good : Controlled a C

def start {C : ℝ} (w : Mark C) := w.a.T (w.j-1)
def late (C : ℝ) := comap (start (C := C)) atTop

variable {C δ : ℝ}

theorem stamp (C : ℝ) : Tendsto start (late C) atTop := tendsto_comap

theorem prior {u : Ultrafilter (Mark C)} (hu : ↑u ≤ late C) :
    Prior ⟨u,start,(stamp C).mono_left hu⟩ Mark.a Mark.j C := by
  let s : Scale (Mark C) := ⟨u,start,(stamp C).mono_left hu⟩
  obtain ⟨_,ht,_⟩ := Read.top s
  exact ⟨.of_forall Mark.good,.of_forall fun _ => le_rfl,_,ht⟩

theorem threshold {P : Mark C → Prop} (h : ∀ᶠ w in late C, P w) :
    ∃ T : ℝ, ∀ w : Mark C, T ≤ start w → P w := by
  obtain ⟨s,hs,hh⟩ := h
  obtain ⟨T,hT⟩ := mem_atTop_sets.mp hs
  exact ⟨T,fun w hw => hh (show start w ∈ s from hT _ hw)⟩

theorem all_real {ι : Type} {u : Ultrafilter ι} {P : ι → ℝ → Prop}
    (h : ∀ f : ι → ℝ, ∀ᶠ i in u, P i (f i)) : ∀ᶠ i in u, ∀ x, P i x := by
  apply lift_forall (P := fun _ => ℝ) (Q := P)
  intro v hv f
  have : v = u := Ultrafilter.eq_of_le hv
  subst v
  exact h f

structure Verified (a : Train) (j : ℕ) (δ : ℝ) : Prop where
  right : ∀ θ, δ ≤ |sin θ| → endTest (origin a j) (pose a.o (crest a j) θ).h
  left : j ≠ 0 → ∀ θ, δ ≤ |sin θ| → (origin a j).y (pose a.o (beginAt a j) θ).h < 0
  point : ∀ t θ v, t ∈ arc a j → δ ≤ |sin θ| → |v| ≤ 1 →
    check (origin a j) (pose a.o t θ) v

theorem verify (C : ℝ) (hp : 0 < δ) : ∀ᶠ w in late C, Verified w.a w.j δ := by
  apply ultra
  intro u hu
  have e := prior hu
  obtain ⟨x,m⟩ := (now e).base
  have h1 : ∀ᶠ w : Mark C in u, ∀ θ, δ ≤ |sin θ| →
      endTest (origin w.a w.j) (pose w.a.o (crest w.a w.j) θ).h :=
    all_real fun _ => Ultrafilter.eventually_imp.mpr (end_good (now e) m hp)
  have h2 : ∀ᶠ w : Mark C in u, w.j ≠ 0 → ∀ θ, δ ≤ |sin θ| →
      (origin w.a w.j).y (pose w.a.o (beginAt w.a w.j) θ).h < 0 :=
    Ultrafilter.eventually_imp.mpr fun hj =>
      all_real fun _ => Ultrafilter.eventually_imp.mpr (start_good e m hj hp)
  have h3 : ∀ᶠ w : Mark C in u, ∀ t θ v, t ∈ arc w.a w.j → δ ≤ |sin θ| → |v| ≤ 1 →
      check (origin w.a w.j) (pose w.a.o t θ) v := by
    refine all_real fun t => all_real fun θ => all_real fun v =>
      Ultrafilter.eventually_imp.mpr fun ht => Ultrafilter.eventually_imp.mpr fun ha =>
      Ultrafilter.eventually_imp.mpr fun hv => ?_
    obtain ⟨_,_,p⟩ := view e m ht hp ha
    exact p.verified hv
  filter_upwards [h1,h2,h3] with w h1 h2 h3 using ⟨h1,h2,h3⟩

theorem verified (C : ℝ) (hp : 0 < δ) :
    ∃ A, ∀ a : Train, Controlled a C → A ≤ a.T 0 → ∀ i, Verified a i δ := by
  obtain ⟨A,hA⟩ := threshold (verify C hp)
  exact ⟨A,fun a h ht i => hA ⟨a,i,h⟩ (ht.trans (a.time_mono.monotone (Nat.zero_le _)))⟩

end
end Tidal.Pulse
