import Tidal.Flux.Tail
import Tidal.Transverse.Fiber

open Set Filter Topology Real
namespace Tidal.Selection
noncomputable section
open Turn State Flux MeasureTheory Shadow

/-! A return can be chosen measurably even off the recurrent set. Inside
the open positive-time region, a closed hitting condition is sigma compact. -/

theorem track_cont {U : Set (State × ℝ)} (h : ∀ z ∈ U, 0 < z.2) : ContinuousOn track U := by
  intro z hz
  obtain ⟨D,hD⟩ := (Flux.regular z.1 (h z hz)).2
  exact hD.hasFDerivAt.continuousAt.continuousWithinAt

theorem project {U : Set (State × ℝ)} (hu : IsOpen U) (ht : ∀ z ∈ U, 0 < z.2)
    {F : Set State} (hf : IsClosed F) :
    MeasurableSet {x | ∃ t : ℝ, (x,t) ∈ U ∧ flow t x ∈ F} := by
  let := hu.locallyCompactSpace
  let := sigmaCompactSpace_of_locallyCompact_secondCountable (X := U)
  have he := isSigmaCompact_univ.of_isClosed_subset
    (hf.preimage (track_cont ht).domRestrict) (subset_univ _)
  have hs := he.image (continuous_fst.comp continuous_subtype_val)
  have h : {x | ∃ t : ℝ, (x,t) ∈ U ∧ flow t x ∈ F} =
      (Prod.fst ∘ Subtype.val) '' ((U.domRestrict track) ⁻¹' F) := by
    ext x
    constructor
    · rintro ⟨t,ht',hF⟩
      exact ⟨⟨(x,t),ht'⟩,hF,rfl⟩
    · rintro ⟨⟨⟨x,t⟩,ht'⟩,hF,rfl⟩
      exact ⟨t,ht',hF⟩
  rw [h]
  obtain ⟨K,hK,h⟩ := hs
  rw [← h]
  exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet

def future := {z : State × ℝ | 0 < z.2}

theorem open_future : IsOpen future := isOpen_lt continuous_const continuous_snd

theorem open_hits {G : Set State} (hg : IsOpen G) :
    IsOpen (future ∩ track ⁻¹' G) :=
  (track_cont (U := future) fun _ h => h).isOpen_inter_preimage open_future hg

theorem always {G F : Set State} (hg : IsOpen G) (hf : IsClosed F) :
    MeasurableSet {x | ∀ t : ℝ, 0 ≤ t → flow t x ∈ F → flow t x ∉ G} := by
  have h := project (open_hits hg) (fun _ hz => hz.1) hf
  rw [show {x | ∀ t : ℝ, 0 ≤ t → flow t x ∈ F → flow t x ∉ G} =
      ((F ∩ G) ∪ {x | ∃ t : ℝ, (x,t) ∈ future ∩ track ⁻¹' G ∧ flow t x ∈ F})ᶜ by
    ext x
    constructor
    · intro hx
      rintro (⟨hf,hg⟩|⟨t,⟨ht,hg⟩,hf⟩)
      · exact hx 0 le_rfl (by simpa) (by simpa)
      exact hx t (le_of_lt ht) hf hg
    · intro hx t ht hf hg
      rcases ht.eq_or_lt with rfl|ht
      · exact hx (Or.inl ⟨by simpa using hf,by simpa using hg⟩)
      exact hx (Or.inr ⟨t,⟨ht,hg⟩,hf⟩)]
  exact ((hf.measurableSet.inter hg.measurableSet).union h).compl

def zeroes (x : State) := {t : ℝ | 0 < t ∧ flow t x 1 = 0}

def next (x : State) := sInf (zeroes x)

theorem closed_section : IsClosed {y : State | y 1 = 0} :=
  isClosed_eq (continuous_apply _) continuous_const

theorem next_nonneg (x : State) : 0 ≤ next x := by
  rcases (zeroes x).eq_empty_or_nonempty with h|h
  · simp [next,h]
  exact le_csInf h fun t ht => ht.1.le

theorem measurable_next : Measurable next := by
  have ha : MeasurableSet {x | (zeroes x).Nonempty} :=
    project open_future (fun _ h => h) closed_section
  refine measurable_of_Iio ?_
  intro a
  by_cases h : 0 < a
  · have hu := open_future.inter (isOpen_lt continuous_snd (continuous_const (y := a)))
    have he := project hu (fun _ hz => hz.1) closed_section
    convert ha.compl.union he using 1
    ext x
    change next x < a ↔ ¬(zeroes x).Nonempty ∨ ∃ t : ℝ, (0 < t ∧ t < a) ∧ flow t x 1 = 0
    rcases (zeroes x).eq_empty_or_nonempty with hx|hx
    · simp [next,hx,h]
    rw [next,csInf_lt_iff (show BddBelow (zeroes x) from ⟨0,fun _ ht => ht.1.le⟩) hx]
    rw [or_iff_right (not_not.mpr hx)]
    simp only [zeroes,mem_ofPred_eq]
    exact exists_congr fun t => by tauto
  rw [show next ⁻¹' Iio a = ∅ by
    ext x; exact iff_of_false ((next_nonneg x).trans' (le_of_not_gt h)).not_gt id]
  exact MeasurableSet.empty

def advance (x : State) := flow (next x) x
def readings (x : State) (i : ℕ) := reading (advance^[i] x)
def angle (x : State) := Shadow.phase (readings x) 0

theorem measurable_advance : Measurable advance := by
  classical
  have hh := (track_cont (U := future) fun _ h => h).measurable_piecewise
    continuous_fst.continuousOn open_future.measurableSet
  convert hh.comp (measurable_id.prodMk measurable_next) using 1
  funext x
  change advance x = (future.piecewise track Prod.fst) (x,next x)
  rcases (next_nonneg x).eq_or_lt with hz|hz
  · rw [piecewise_eq_of_notMem _ _ _ (show (x,next x) ∉ future from not_lt.mpr hz.ge),advance,← hz,flow_zero]
  exact (piecewise_eq_of_mem future track Prod.fst (show (x,next x) ∈ future from hz)).symm

theorem cont_n : Continuous n := (continuous_apply 3).rexp

theorem cont_h : Continuous State.h := by
  have hj : Continuous j :=
    (continuous_apply 0).neg.rexp.mul (continuous_sinh.comp (continuous_apply 1))
  exact cont_n.add (((((continuous_apply 2).pow 2).add (hj.pow 2)).add (continuous_apply 4).rexp).div
    (continuous_const.mul cont_n) (fun x => by change 4*n x ≠ 0; unfold n; positivity))

theorem cont_v : Continuous speed := (continuous_apply _).abs

theorem cont_gap : Continuous gap := ((cont_h.pow 2).sub (cont_v.pow 2)).sqrt

theorem cont_r : Continuous reading :=
  cont_v.div (cont_h.add cont_gap) fun x =>
    (add_pos_of_pos_of_nonneg (hpos x) (sqrt_nonneg _)).ne'

theorem measurable_angle : Measurable angle := by
  have hm (i k : ℕ) : Measurable fun x => back (readings x) i k 0 := by
    induction k generalizing i with
    | zero => exact measurable_const
    | succ k ih =>
      exact Measurable.ite
        (measurableSet_le (cont_r.measurable.comp (measurable_advance.iterate i)) measurable_const)
        ((ih (i+1)).div (measurable_const.add (ih (i+1))))
        (measurable_const.div (measurable_const.add (ih (i+1))))
  exact measurable_of_tendsto_metrizable (hm 0)
    (tendsto_pi_nhds.mpr fun x => Shadow.limit (readings x) 0)

variable {o : Orbit} {s t : ℝ}

theorem advance_crossing (h0 : o.a = 0) (hc : o.Crossing s t) :
    advance (chart o s) = chart o t := by
  have hs := h0.ge.trans hc.start
  have hp (u : ℝ) (hu : 0 ≤ u) : flow u (chart o s) = chart o (u+s) := by
    rw [← path h0 rfl hs,← flow_add _ hu hs,path h0 rfl (add_nonneg hu hs)]
  have ht := sub_pos.mpr hc.ordered
  have hl : IsLeast (zeroes (chart o s)) (t-s) := by
    refine ⟨⟨ht,by rw [hp _ ht.le,sub_add_cancel]; exact hc.right⟩,?_⟩
    intro u hu
    obtain ⟨hu,hz⟩ := hu
    rw [hp _ hu.le] at hz
    by_contra! h
    have hh := hc.inside (u+s) ⟨by linarith,by linarith⟩
    change o.s (u+s) = 0 at hz
    simp [hz] at hh
  rw [advance,next,hl.csInf_eq,hp _ ht.le,sub_add_cancel]

theorem sample (a : Train) (h0 : a.o.a = 0) (i j : ℕ) :
    advance^[j] (chart a.o (a.z i)) = chart a.o (a.z (i+j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,advance_crossing h0 (a.chain (i+j)),Nat.add_assoc]

theorem read_chart (a : Train) (i : ℕ) : reading (chart a.o (a.z i)) = a.r i := by
  rw [reading,chart_h (a.starts _)]
  rfl

theorem angle_at (a : Train) (h0 : a.o.a = 0) (i : ℕ) :
    angle (chart a.o (a.z i)) = Shadow.phase a.r i := by
  have he (k j : ℕ) :
      back (readings (chart a.o (a.z i))) j k 0 = back a.r (i+j) k 0 := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => simp only [back,readings,sample a h0,read_chart,ih,Nat.add_assoc]
  exact tendsto_nhds_unique (Shadow.limit _ _)
    ((Shadow.limit a.r i).congr fun k => (he k 0).symm)

end
end Tidal.Selection
