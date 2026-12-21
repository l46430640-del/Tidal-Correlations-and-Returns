import Tidal.Chronicles.Suffix

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

def dates (R : ℕ → ℝ) (J : ℕ → ℕ) (d : ℝ) (n : ℕ) := R (J n)+d

theorem ordered (h : Latitude.Lists a R (fun i => i ∈ range J) (since d E))
    (hj : StrictMono J) :
    ∀ᶠ t in atTop, Ordered (E ∩ Ici t)
      (fun n => dates R J d (Timing.index (dates R J d) t + n)) := by
  have hm : Monotone (dates R J d) :=
    fun _ _ hk => add_le_add_left (h.monotone (hj.monotone hk)) _
  have ht : Tendsto (dates R J d) atTop atTop :=
    tendsto_atTop_add_const_right atTop d (h.diverges.comp hj.tendsto_atTop)
  apply truncation hm ht
  · filter_upwards [hj.tendsto_atTop.eventually h.enumerates] with i hi j hij
    have hv := h.inside (J i)
    have hu := arc_order (hj hij) (right_mem_Icc.mpr (hv.1.trans hv.2)) (h.inside (J j))
    exact add_lt_add_left ((hi.1 (mem_range_self i)).trans_le hu) d
  have hd : Tendsto (fun y => y-d) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-d) tendsto_id
  filter_upwards [hd.eventually (Passage.arc_late a h.enumerates),
    hd.eventually (eventually_ge_atTop (a.z 0))] with t he hz
  constructor
  · intro ht'
    obtain ⟨i,hi⟩ := cover hz
    have ht'' : t-d ∈ since d E := by change t-d+d ∈ E; rwa [sub_add_cancel]
    obtain ⟨⟨k,rfl⟩,hk⟩ := ((he i hi).2 _ hi).mp ht''
    exact ⟨k,by rw [dates,← hk,sub_add_cancel]⟩
  rintro ⟨k,rfl⟩
  have hx : dates R J d k-d = R (J k) := add_sub_cancel_right ..
  rw [hx] at he
  exact ((he _ (h.inside (J k))).2 _ (h.inside _)).mpr ⟨mem_range_self _,rfl⟩

def GaussRecord (E : Set ℝ) (F : ℝ → ℝ) :=
  ∀ᶠ t in atTop, ∃ R : ℕ → ℝ, Ordered (samples E F (Iio 2) ∩ Ici t) R ∧
    Gauss (fun n => F (R n)-1)

theorem Origin.eras (e : Origin o C d a x J) (h : Live a d R E F) : GaussRecord E F := by
  have hs : Latitude.Lists a R (fun i => i ∈ range J) (since d (samples E F (Iio 2))) :=
    Stream.retained h e.chain e.control
  filter_upwards [ordered hs e.chain.increasing] with t ht
  exact ⟨_,ht,drop (Stream.series h e.chain e.typical) (Timing.index (dates R J d) t)⟩

theorem retained (h : Survey o C) (p : Path o γ δ)
    (hv : ∀ᶠ t in atTop, (V t).unit) (m : Device) :
    GaussRecord (m.events o γ) (m.value o γ V) := by
  obtain ⟨_,_,_,_,_,e⟩ := origin h 0
  exact e.eras (e.stream p hv m)

end
end Tidal.Chronicles
