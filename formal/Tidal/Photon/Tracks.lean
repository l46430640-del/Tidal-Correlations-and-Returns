import Tidal.Photon.Shell

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

abbrev Film := Trajectory Space
abbrev Movie := ℝ × Film

def dial (o : Orbit) (l : ℝ) := fraction o l id
def tick (o : Orbit) (l : ℝ) := speed o l id (fun _ => 1)

theorem dial_clock (h : Travel o l) : Clock (dial o l) (tick o l) :=
  clock h.zero Travel.identity h.positive h.limit

theorem tick_mul (h : Travel o l) (t : ℝ) : tick o l t * l = o.R t := by
  simp [tick,speed,div_mul_cancel₀ _ h.positive.ne']

def atDial (o : Orbit) (l : ℝ) (X : Film) : ℝ → Space := extend X ∘ dial o l

theorem view_continuous (h : Travel o l) (ht : 0 ≤ t) (X : Film) :
    ContinuousAt (fun p : Film × ℝ => atDial o l p.1 p.2) (X,t) := by
  have hd : ContinuousAt (fun p : Film × ℝ => dial o l p.2) (X,t) :=
    ((dial_clock h).speed t ht).continuousAt.comp (f := Prod.snd) (x := (X,t)) continuousAt_snd
  exact continuousAt_fst.eval (continuous_projIcc.continuousAt.comp hd)

def positive (o : Orbit) (c l : ℝ) : Set Movie :=
  {p | p.1 ≠ 0 ∧ ∃ y : Space, ∀ t ≥ 0,
    atDial o l p.2 t = scale |p.1| (Optical.phase o c y t)}

/-- Close the family of massive Hamiltonian orbits in the uniform norm,
including the zero-area endpoint. -/
def tracks (o : Orbit) (c l : ℝ) : Set Movie := closure (positive o c l)

theorem represent (h : Travel o l) (ha : a ≠ 0) (c : ℝ) (y : Space) :
    ∃ X : Film, (a,X) ∈ positive o c l ∧
      ∀ t ≥ 0, atDial o l X t = scale |a| (Optical.phase o c y t) := by
  obtain ⟨g⟩ := exists_gauge h.zero c
  have hc := (dilation |a|).continuous
  obtain ⟨X,_,he⟩ := (dial_clock h).compactify
    (x := fun t => dilation |a| (Optical.phase o c y t))
    (fun t ht => (massive h.zero ht ha c y (tick_mul h t)).continuousAt.continuousWithinAt)
    ((hc.tendsto _).comp (h.tends g y))
  exact ⟨X,⟨ha,y,he⟩,he⟩

theorem begin_at (h : Travel o l) (X : Film) : atDial o l X 0 = X 0 := by
  rw [atDial,Function.comp_apply,(dial_clock h).start]
  exact extend_eq X 0

variable {X : Film} {y : Space}

theorem launch (h : Travel o l)
    (he : ∀ t ≥ 0, atDial o l X t = scale |a| (Optical.phase o c y t)) :
    X 0 = scale |a| y := by
  rw [← begin_at h,he _ le_rfl,launched h.zero]

theorem landing (h : Travel o l) (g : FinalGauge o c)
    (he : ∀ t ≥ 0, atDial o l X t = scale |a| (Optical.phase o c y t)) :
    X 1 = scale |a| (land g y) :=
  tendsto_nhds_unique_of_eventuallyEq ((dial_clock h).tendsto X)
    (((dilation |a|).continuous.tendsto _).comp (h.tends g y))
    ((eventually_ge_atTop 0).mono he)

theorem readings (h : Travel o l) (X : Film) (u : unitInterval) :
    u = 1 ∨ ∃ t ≥ 0, dial o l t = u ∧ X u = atDial o l X t := by
  rcases u.2.2.eq_or_lt with hu | hu
  · exact .inl (Subtype.ext hu)
  obtain ⟨ht,he⟩ := (dial_clock h).right (show (u:ℝ) ∈ Ico (0:ℝ) 1 from ⟨u.2.1,hu⟩)
  exact .inr ⟨_,ht,he,by rw [atDial,Function.comp_apply,he,Volterra.extend_eq]⟩

end
end Tidal.Photon
