import Tidal.Transits.Optional
import Tidal.Generic.Survey

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

/-- A single origin and a single era sequence may serve all observers. -/
structure Origin (o : Orbit) (C d : ℝ) (a : Train) (x : ℝ) (J : ℕ → ℕ) : Prop where
  later : Later o a.o d
  control : Controlled a C
  chain : Timing.Chain a x J C
  typical : Standard x

theorem origin (h : Survey o C) (L : ℝ) :
    ∃ d ≥ L, ∃ a x J, Origin o C d a x J := by
  obtain ⟨d,p,σ,l,a,hd,_,g⟩ := checkpoint h.returns one_pos L
  obtain ⟨J,hJ⟩ := Timing.chain g.family g.member g.launch
  exact ⟨d,hd,a,_,J,g.later h.zero rfl,g.control,hJ,g.law⟩

theorem optical (h : Later o w d) (hu : 0 ≤ u) (hv : u ≤ v) :
    Sheets.epoch w v - Sheets.epoch w u = Sheets.epoch o (v+d) - Sheets.epoch o (u+d) := by
  let f := shift d (Sheets.epoch o)
  have hd (t : ℝ) (ht : t ∈ Icc u v) : HasDerivAt f (w.R t) t := by
    have hp := hu.trans ht.1
    rw [h.area hp]
    exact (Sheets.depoch (h.zero.le.trans (add_nonneg hp h.time))).comp_add_const t d
  have he (t : ℝ) (ht : t ∈ Icc u v) := Sheets.depoch (h.start.le.trans (hu.trans ht.1))
  exact le_antisymm (deriv_compare (g := f) hv fun t ht => ⟨_,_,he t ht,hd t ht,le_rfl⟩)
    (deriv_compare (f := f) hv fun t ht => ⟨_,_,hd t ht,he t ht,le_rfl⟩)

theorem journey (h : Later o w d) (hp : Path o γ δ) :
    Path w (shift d γ) δ := by
  have hs : Tendsto (fun v => v+d) atTop atTop :=
    tendsto_atTop_add_const_right atTop d tendsto_id
  refine ⟨hp.margin,hs.eventually hp.away,?_⟩
  filter_upwards [eventually_ge_atTop 0,hs.eventually hp.speed] with u hu he v hv
  rw [optical h hu hv]
  exact he _ (by gcongr : u+d ≤ v+d)

def since (d : ℝ) (E : Set ℝ) := {s | s+d ∈ E}

theorem count (d t u : ℝ) (E : Set ℝ) :
    (since d E ∩ Ico u t).ncard = (E ∩ Ico (u+d) (t+d)).ncard := by
  have he : (fun s => s+d) '' (since d E ∩ Ico u t) = E ∩ Ico (u+d) (t+d) := by
    ext z
    constructor
    · rintro ⟨s,⟨hs,hl,hr⟩,rfl⟩
      exact ⟨hs,add_le_add_left hl _,add_lt_add_left hr _⟩
    rintro ⟨hz,hl,hr⟩
    exact ⟨z-d,⟨by simpa only [since,mem_ofPred_eq,sub_add_cancel] using hz,
      by linarith,by linarith⟩,sub_add_cancel ..⟩
  rw [← he]
  exact (InjOn.ncard_image (fun _ _ _ _ h => add_right_cancel h)).symm

theorem restart (h : Latitude.Frequency (since d E) F x)
    (hf : F =ᶠ[atTop] shift d D) : Latitude.Frequency E D x := by
  have ht : Tendsto (fun y => y-d) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-d) tendsto_id
  filter_upwards [ht.eventually h] with t₀ hh
  apply Generic.unshift (t := d)
  apply hh.congr'
  filter_upwards [hf] with t he
  rw [he,count,sub_add_cancel]
  rfl

end
end Tidal.Chronicles
