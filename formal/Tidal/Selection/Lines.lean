import Tidal.Selection.Powers

open Set Filter Topology Real
namespace Tidal.Selection
noncomputable section
open Turn State Flux MeasureTheory Shadow

/-! Pull arbitrary null exceptions in the Gauss phase back to the whole
four-dimensional crossing section. The estimate is uniform in p and phi. -/

def datum (u : Base) (l : ℝ) := fill 1 0 (unpack.symm (l,u))

theorem datum_eq (u : Base) (l : ℝ) : datum u l = ![u 0,0,u 1,l,u 2] := by
  ext i
  fin_cases i <;> rfl

theorem measurable_fill : Measurable (fill 1 0) :=
  (split 1).symm.measurable.comp (measurable_const.prodMk measurable_id)

theorem measurable_datum : Measurable fun z : Base × ℝ => datum z.1 z.2 :=
  measurable_fill.comp (unpack.symm.measurable.comp measurable_swap)

theorem from_lines {P : State → Prop} (hm : MeasurableSet {x | P x})
    (h : ∀ u : Base, ∀ᵐ l ∂volume, P (datum u l)) :
    ∀ᵐ s ∂volume, P (fill 1 0 s) := by
  have hh : ∀ᵐ z ∂(volume.prod volume : Measure (Base × ℝ)), P (datum z.1 z.2) :=
    (Measure.ae_prod_iff_ae_ae (measurable_datum hm)).mpr (Eventually.of_forall h)
  have hp : MeasurePreserving unpack volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 2
  filter_upwards [hp.quasiMeasurePreserving.ae
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh)] with s hs
  simpa only [datum,Prod.fst_swap,Prod.snd_swap,Prod.mk.eta,MeasurableEquiv.symm_apply_apply] using hs

def side (σ : ℝ) := {x : State | 0 ≤ σ*(2*n x-State.h x)}
def line (C σ : ℝ) (u : Base) := datum u ⁻¹' (domain C ∩ side σ)
def z (u : Base) (l : ℝ) := angle (datum u l)

theorem measurable_line (C σ : ℝ) (u : Base) : MeasurableSet (line C σ u) := by
  have hs : MeasurableSet (side σ) :=
    (isClosed_le continuous_const
      (continuous_const.mul ((continuous_const.mul cont_n).sub cont_h))).measurableSet
  exact (measurable_datum.comp (measurable_const.prodMk measurable_id)) ((measurable_domain C).inter hs)

theorem choose_side (x : State) : x ∈ side 1 ∨ x ∈ side (-1) := by
  simp only [side,mem_ofPred_eq,one_mul,neg_one_mul,neg_nonneg]
  exact le_total ..

structure Eligible (C T : ℝ) : Prop where
  grow : ∀ t ≥ T, grows C t
  strong : ∀ a, Transverse.Polynomial a (4*C) → T ≤ a.T 0 → Transverse.Strong a (4*C) (3/2) 1
  fibers : ∀ (p φ σ : ℝ) (E : Set ℝ) (f : ℝ → ℝ), MeasurableSet E →
    (∀ l ∈ E, Transverse.Realizes (4*C) T p φ σ l (f l)) → Fiber E f (4*T^6)
  tiny : exp (-((3/2)*T)) < 1/100
  inverse : 4*T^6 < exp T

theorem eligible (C : ℝ) : ∀ᶠ T in atTop, Eligible C T := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (growing C)
  filter_upwards [eventually_ge_atTop b,
    Transverse.eventually_strong (4*C) (le_refl 1) (by norm_num : (1:ℝ)<3/2) (by norm_num),
    Transverse.fibers (4*C),eventually_ge_atTop (100:ℝ),dominates one_pos 6 4] with T ht hs hf hh hi
  refine ⟨fun t hu => hb t (ht.trans hu),hs,hf,?_,by simpa using hi⟩
  rw [exp_neg,inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [add_one_le_exp ((3/2)*T)])

variable {C σ T : ℝ} {u : Base} {x : State}

theorem Eligible.fiber (h : Eligible C (u 0)) (hs : σ = 1 ∨ σ = -1) :
    Fiber (line C σ u) (z u) (4*(u 0)^6) := by
  apply h.fibers (u 1) (exp (u 2)) σ _ _ (measurable_line ..)
  exact fun l hl => realizes hl.1 rfl h.grow hs hl.2

theorem Eligible.regular (h : Eligible C (x 0)) (hx : x ∈ domain C)
    {a : Train} (ha : Launch a x) : Transverse.Strong a (4*C) (3/2) 1 :=
  h.strong a (ha.sizes hx h.grow).1 ha.T_eq.ge

theorem aesection {P : ℝ → Prop} (hp : ∀ᵐ y ∂Tidal.phase, P y)
    (ht : ∀ t ≥ T, Eligible C t) :
    ∀ᵐ s ∂volume, T ≤ fill 1 0 s 0 → fill 1 0 s ∈ domain C → P (angle (fill 1 0 s)) := by
  obtain ⟨B,hB,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hh : ∀ᵐ y ∂Tidal.phase, y ∉ B := ae_iff.mpr (by simpa using h0)
  let G := {x : State | T ≤ x 0} ∩ domain C ∩ (angle ⁻¹' B)
  have hg : MeasurableSet G := ((measurableSet_le measurable_const (measurable_pi_apply _)).inter
    (measurable_domain C)).inter (measurable_angle hm)
  have hl : ∀ u : Base, ∀ᵐ l ∂volume, datum u l ∉ G := by
    intro u
    by_cases hu : T ≤ u 0
    · have he := ht _ hu
      filter_upwards [(ae_restrict_iff' (measurable_line ..)).mp
        ((he.fiber (Or.inl rfl : (1:ℝ) = 1 ∨ _)).pull hh),
        (ae_restrict_iff' (measurable_line ..)).mp
        ((he.fiber (Or.inr rfl : (-1:ℝ) = 1 ∨ _)).pull hh)] with l hl hr hb
      rcases choose_side (datum u l) with hs|hs
      · exact hl ⟨hb.1.2,hs⟩ hb.2
      exact hr ⟨hb.1.2,hs⟩ hb.2
    exact Eventually.of_forall fun _ hg => hu hg.1.1
  filter_upwards [from_lines (P := fun x => x ∉ G) hg.compl hl] with s hs hu hx
  exact Classical.byContradiction fun h => hs ⟨⟨hu,hx⟩,hB h⟩

theorem hits_ae {P : State → Prop} (h : ∀ᵐ s ∂volume, P (fill 1 0 s)) :
    ∀ᵐ x ∂volume, ∀ t ≥ 0, flow t x 1 = 0 → P (flow t x) := by
  filter_upwards [section_null 1 0 (ae_iff.mp h)] with x hx t ht hz
  have he := not_not.mp (hx t ht hz)
  have hi : fill 1 0 (erase 1 (flow t x)) = flow t x := by
    simpa only [split_eq,hz,fill_eq] using (split 1).symm_apply_apply (flow t x)
  rwa [hi] at he

theorem later_hits {P : State → Prop} (T₀ : ℝ) (h : ∀ᵐ s ∂volume, P (fill 1 0 s)) :
    ∀ᵐ s ∂volume, ∀ t ≥ 1, flow t (fill 0 T₀ s) 1 = 0 → P (flow t (fill 0 T₀ s)) := by
  filter_upwards [slice 0 T₀ (hits_ae h) one_pos] with s hs t ht hz
  obtain ⟨v,hv,hh⟩ := hs (exp_pos _).ne'
  have he := (flow_add (fill 0 T₀ s) (sub_nonneg.mpr (hv.2.le.trans ht)) hv.1.le).symm
  rw [sub_add_cancel] at he
  rw [← he] at hz ⊢
  exact hh _ (by linarith [hv.2]) hz

theorem diverge (ha : Active x) : Tendsto (fun t => flow t x 0) atTop atTop := by
  obtain ⟨o,h0,he⟩ := exists_orbit ha
  exact o.T_atTop.congr' ((eventually_ge_atTop (0:ℝ)).mono
    fun _ ht => congrArg (fun y : State => y 0) (path h0 he ht).symm)

def TypicalTail (P : ℝ → Prop) (x : State) :=
  ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ᶠ t : ℝ in atTop,
     flow t x ∈ domain C ∧ Eligible C (flow t x 0) ∧ (flow t x 1 = 0 → P (angle (flow t x)))

/-- Any prescribed full-measure phase law holds at *every* sufficiently
late zero, on almost every active datum at any fixed initial area time. -/
theorem transfer {P : ℝ → Prop} (hp : ∀ᵐ y ∂Tidal.phase, P y) (T₀ : ℝ) :
    ∀ᵐ s ∂volume, Active (fill 0 T₀ s) → TypicalTail P (fill 0 T₀ s) := by
  choose A hA using fun C : ℕ => eventually_atTop.1 (eligible C)
  filter_upwards [area_tail T₀,ae_all_iff.mpr fun C => later_hits T₀
    (P := fun x => A C ≤ x 0 → x ∈ domain C → P (angle x)) (aesection hp (hA C))]
    with s hs hh ha
  obtain ⟨C,hC,h⟩ := hs ha
  refine ⟨C,hC,?_⟩
  filter_upwards [of_tail ha hC h,(diverge ha).eventually (eventually_ge_atTop (A C)),
    eventually_ge_atTop (1:ℝ)] with t hd ht ht'
  exact ⟨hd,hA C _ ht,fun hz => hh C t ht' hz ht hd⟩

end
end Tidal.Selection
