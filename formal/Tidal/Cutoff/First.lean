import Tidal.Cutoff.Depth

open Set Filter Topology Real
namespace Tidal.Cutoff
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical
open Pulse Spectral

/-! A continuous, unbounded reading is sufficient. The running
maximum through an event is strictly below the cutoff precisely
when the event precedes the first hitting time. -/

def through (f : ℝ → ℝ) (a t : ℝ) := sSup (f '' Icc a t)
def stop (f : ℝ → ℝ) (a b : ℝ) := sInf {t | t ∈ Ici a ∧ b ≤ f t}

variable {f : ℝ → ℝ} {a b t u : ℝ}

theorem maximum (hf : ContinuousOn f (Ici a)) (ht : a ≤ t) :
    ∃ x ∈ Icc a t, through f a t = f x ∧ ∀ y ∈ Icc a t, f y ≤ f x := by
  obtain ⟨x,hx,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (hf.mono Icc_subset_Ici_self)
  have hg := isMaxOn_iff.mp hh
  refine ⟨x,hx,IsGreatest.csSup_eq ?_,hg⟩
  exact ⟨mem_image_of_mem _ hx,by rintro _ ⟨y,hy,rfl⟩; exact hg y hy⟩

theorem attains (hf : ContinuousOn f (Ici a)) (ht : a ≤ t) (hu : u ∈ Icc a t) :
    f u ≤ through f a t := by
  obtain ⟨x,_,he,hx⟩ := maximum hf ht
  exact (hx _ hu).trans_eq he.symm

theorem monotone (hf : ContinuousOn f (Ici a)) : MonotoneOn (through f a) (Ici a) := by
  intro t ht u hu htu
  obtain ⟨x,hx,he,_⟩ := maximum hf ht
  exact he.le.trans (attains hf hu (Icc_subset_Icc le_rfl htu hx))

theorem first (hf : ContinuousOn f (Ici a)) (hu : Tendsto f atTop atTop) (b : ℝ) :
    IsLeast {t | t ∈ Ici a ∧ b ≤ f t} (stop f a b) := by
  have hc : IsClosed {t | t ∈ Ici a ∧ b ≤ f t} :=
    isClosed_Ici.isClosed_le continuousOn_const hf
  exact hc.isLeast_csInf (((eventually_ge_atTop a).and
    (hu.eventually (eventually_ge_atTop b))).exists) ⟨a,fun _ ht => ht.1⟩

theorem equality (hf : ContinuousOn f (Ici a)) (hu : Tendsto f atTop atTop)
    (hb : f a ≤ b) : f (stop f a b) = b := by
  have hh := first hf hu b
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show a ≤ stop f a b from hh.1.1)
    (hf.mono Icc_subset_Ici_self) (show b ∈ Icc (f a) (f (stop f a b)) from ⟨hb,hh.1.2⟩)
  rwa [le_antisymm (hh.2 (show x ∈ {t | t ∈ Ici a ∧ b ≤ f t} from ⟨hx.1,he.ge⟩)) hx.2]

theorem before (hf : ContinuousOn f (Ici a)) (hu : Tendsto f atTop atTop) (ht : a ≤ t) :
    through f a t < b ↔ t < stop f a b := by
  have hh := first hf hu b
  constructor
  · exact fun h => lt_of_not_ge fun he => h.not_ge (hh.1.2.trans (attains hf ht ⟨hh.1.1,he⟩))
  intro h
  obtain ⟨x,hx,he,_⟩ := maximum hf ht
  rw [he]
  exact lt_of_not_ge fun hb => (hx.2.trans_lt h).not_ge (hh.2 (show x ∈
    {t | t ∈ Ici a ∧ b ≤ f t} from ⟨hx.1,hb⟩))

end
end Tidal.Cutoff
