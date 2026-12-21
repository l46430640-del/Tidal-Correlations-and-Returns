import Tidal.Chronicles.Cut

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

theorem census (h : Live a d R E F) (B : Set ℝ) {g : ℕ → ℝ} {f : ℝ → ℝ}
    (hg : ∀ᶠ i in atTop, f (R i+d) = g i) :
    ∀ᶠ s in atTop, ∀ t : ℝ,
      (∑ᶠ z ∈ samples E F B ∩ Ico (s+d) (t+d), f z) =
        Images.sum (fun i => R i ∈ samples (since d E) (shift d F) B ∧ s ≤ R i)
          g (Timing.index R t) := by
  have he := eventual h (hg.and (identifies h d))
  obtain ⟨A,hA⟩ := eventually_atTop.mp (he.and (covers h))
  filter_upwards [eventually_ge_atTop (A-d)] with s hs t
  let P := fun i => R i ∈ samples (since d E) (shift d F) B ∧ s ≤ R i
  let I := (Finset.range (Timing.index R t)).filter P
  let r := fun i => R i+d
  have hm := (Stream.lists h univ).monotone
  have ht := (Stream.lists h univ).diverges
  have hi (i : ℕ) : i ∈ I ↔ R i < t ∧ P i := by
    rw [Finset.mem_filter,Finset.mem_range,Timing.index_iff hm ht]
  have hw : samples E F B ∩ Ico (s+d) (t+d) = r '' (I : Set ℕ) := by
    ext z
    constructor
    · rintro ⟨hz,hl,hr⟩
      obtain ⟨i,rfl⟩ := (hA z ((sub_le_iff_le_add.mp hs).trans hl)).2.mp hz.1
      exact ⟨i,(hi i).mpr ⟨lt_of_add_lt_add_right hr,hz,le_of_add_le_add_right hl⟩,rfl⟩
    rintro ⟨i,hi',rfl⟩
    obtain ⟨hl,hz,hr⟩ := (hi i).mp hi'
    exact ⟨hz,add_le_add_left hr d,add_lt_add_left hl d⟩
  have hu (i : ℕ) (hI : i ∈ I) := (hA (r i)
    ((sub_le_iff_le_add.mp hs).trans (add_le_add_left ((hi i).mp hI).2.2 d))).1 i rfl
  have hj : InjOn r (I : Set ℕ) := by
    intro i hI j hJ eq
    exact (hu i hI).2.symm.trans ((congrArg (slot R d) eq).trans (hu j hJ).2)
  rw [hw,finsum_mem_image hj,finsum_mem_coe_finset,Images.sum]
  calc
    _ = ∑ i ∈ I, g i := Finset.sum_congr rfl fun i hi' => (hu i hi').1
    _ = _ := by
      rw [Finset.sum_filter P g]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [P]
      split_ifs <;> rfl

theorem weighted (e : Origin o C d a x J) (h : Live a d R E F) (p : Path o ψ δ)
    (hu : 1 ≤ u) (hv : u < v) (hB : Images.Bin u v B)
    {G : Images.Triple → ℝ} (hc : Continuous G) {Y : ℝ → Images.Triple}
    (hy : ∀ᶠ i in atTop, Y (R i+d) = Images.triple a (shift d ψ) i) :
    ∀ᶠ s in atTop, Tendsto (fun t =>
      (∑ᶠ z ∈ samples E F B ∩ Ico s t, G (Y z)) /
      ((samples E F B ∩ Ico s t).ncard:ℝ)) atTop
      (𝓝 ((∫ y in u..v, G (Images.curve y)/y)/(log v-log u))) := by
  have hh := Images.event_law e.chain e.control e.typical (journey e.later p) h hu hv hB hc
  have hw := census h B (f := G ∘ Y) (g := G ∘ Images.triple a (shift d ψ))
    (hy.mono fun _ hi => congrArg G hi)
  have hd : Tendsto (fun y => y-d) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-d) tendsto_id
  filter_upwards [hd.eventually (hh.and hw)] with s hs
  apply Generic.unshift (t := d)
  refine hs.1.congr fun t => ?_
  have hh' := hs.2 t
  rw [sub_add_cancel] at hh'
  rw [← hh']
  have he := count d t (s-d) (samples E F B)
  rw [sub_add_cancel] at he
  exact congrArg (fun k : ℕ => (∑ᶠ z ∈ samples E F B ∩ Ico s (t+d), G (Y z))/(k:ℝ)) he

end
end Tidal.Chronicles
