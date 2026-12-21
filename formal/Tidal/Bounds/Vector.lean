import Tidal.Bounds.Correct
import Tidal.Bounds.Taylor

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
variable {A : α → ℝ} {ι : Type*} [Fintype ι] {X E : Type*}
  [NormedAddCommGroup E] {d : α → ι → E}

theorem Bounded.vector (hd : ∀ j, Bounded s (fun i => d i j)) : Bounded s d := by
  choose k hk using hd
  obtain ⟨b,hb⟩ := (finite_range k).exists_le
  refine ⟨b,?_⟩
  filter_upwards [eventually_all.mpr hk,s.nonneg] with i hi hs
  exact (pi_norm_le_iff_of_nonneg (s.pos _ _).le).mpr fun j =>
    (hi j).trans (Scale.mono hs (hb _ (mem_range_self j)))

theorem Tiny.vector (h : Late s A) (hd : ∀ j, Tiny s A (fun i => d i j)) :
    Tiny s A d := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    refine ⟨1,zero_lt_one,.of_forall fun i => ?_⟩
    exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr isEmptyElim
  | inr he =>
    choose c hc h' using fun j => (hd j).weak h
    obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
    refine ⟨c k,hc k,?_⟩
    have hu := eventually_all.mpr fun j => h' j _ (hk j (Finset.mem_univ j))
    exact hu.mono fun _ hi => (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hi

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℂ E]
  {u : α → X → ι → E}

theorem Tame.vector (hu : ∀ j, Tame s (fun i x => u i x j)) : Tame s u :=
  ⟨(eventually_all.mpr fun j => (hu j).diff).mono fun _ hi => differentiableAt_pi.mpr hi,
    Bounded.vector fun j => (hu j).size⟩

theorem Rapid.vector (h : Late s A) (hu : ∀ j, Rapid s A (fun i x => u i x j)) :
    Rapid s A u :=
  ⟨(eventually_all.mpr fun j => (hu j).diff).mono fun _ hi => differentiableAt_pi.mpr hi,
    Tiny.vector (h.space X) fun j => (hu j).size⟩

theorem Tame.entry (hu : Tame s u) (j : ι) : Tame s (fun i x => u i x j) := by
  obtain ⟨c,hc⟩ := hu.size
  exact ⟨hu.diff.mono fun _ hi => differentiableAt_pi.mp hi j,
    c,hc.mono fun z hi => (norm_le_pi_norm (u z.1 z.2) j).trans hi⟩

theorem Rapid.entry (hu : Rapid s A u) (j : ι) : Rapid s A (fun i x => u i x j) :=
  ⟨hu.diff.mono fun _ hi => differentiableAt_pi.mp hi j,
    hu.size.mono (.of_forall fun z => norm_le_pi_norm (u z.1 z.2) j)⟩

theorem exact_parameters {f : α → (ι → ℂ) → ι → ℂ} {d : α → ι → ℂ}
    (h : Late s A) (hd : ∀ᶠ i in s.l, Disk.IsReal (d i))
    (hr : ∀ᶠ z in (s.space (ι → ℂ)).l, Disk.IsReal z.2 → Disk.IsReal (f z.1 z.2))
    (hf : ∀ j, Rapid s A (fun i p => f i p j - (d i j + p j))) :
    ∃ p : α → ι → ℂ, Tiny s A p ∧ ∀ᶠ i in s.l, Disk.IsReal (p i) ∧ f i (p i) = d i := by
  have hu : Rapid s A (fun i p => f i p - (d i + p)) := Rapid.vector h hf
  have hs : ∀ᶠ z in (s.space (ι → ℂ)).l, Disk.IsReal z.2 →
      Disk.IsReal (-(f z.1 z.2 - (d z.1 + z.2))) := by
    filter_upwards [hr,Scale.lift _ hd] with z hz hd' hp
    exact ((hz hp).sub (hd'.add hp)).neg
  obtain ⟨p,hp,_,h'⟩ := hu.neg.correct h Disk.IsReal.closed Disk.IsReal.zero hs
  refine ⟨p,hp,?_⟩
  filter_upwards [h'] with i hi
  refine ⟨hi.1,?_⟩
  have he : -(f i (p i) - (d i + p i)) = p i := hi.2.1
  rw [neg_sub,sub_eq_iff_eq_add] at he
  exact add_right_cancel (he.trans (add_comm _ _)) |>.symm

end
end Tidal.Bounds
