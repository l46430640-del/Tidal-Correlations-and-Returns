import Tidal.Chronicles.Timeline

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

def Rates (E : Set ℝ) (F D : ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, 1 ≤ u → u ≤ v → ∀ B : Set ℝ, Ioo u v ⊆ B → B ⊆ Icc u v →
    Latitude.Frequency (samples E F B) D (6*(log v-log u)/π^2)

theorem causal (h : Survey o C) (p : Path o γ δ)
    (hv : ∀ᶠ t in atTop, (V t).unit) (m : Device) :
    Rates (m.events o γ) (m.value o γ V) (fun s => log (o.T s)) := by
  obtain ⟨_,_,_,_,_,e⟩ := origin h 0
  exact fun _ _ hu hv' _ hl hh => e.area (e.stream p hv m) hu hv' hl hh

theorem normal_time (h : Survey o C) (hτ : 0 < τ)
    (hD : ∀ᶠ t in atTop, HasDerivAt D (lapse o t θ) t) :
    Tendsto (fun s => log (log (τ/Summits.remaining D s))/log (o.T s)) atTop (𝓝 1) := by
  obtain ⟨_,_,_,_,_,e⟩ := origin h 0
  exact e.normal hD hτ

theorem flight_time (h : Survey o C) (hτ : 0 < τ) (hg : Particle.Geodesic o γ V) :
    Tendsto (fun s => log (log (τ/Duration.left o γ V s))/log (o.T s)) atTop (𝓝 1) := by
  obtain ⟨_,_,_,_,_,e⟩ := origin h 0
  exact e.flight hg hτ

def rest (_ : ℝ) : Particle.Velocity := ⟨1,0,0,0⟩

theorem rests (t : ℝ) : (rest t).unit := by norm_num [Particle.Velocity.unit,rest]

theorem fixed (o : Orbit) (hθ : sin θ ≠ 0) : Path o (fun _ => θ) |sin θ| := by
  refine Transits.path (abs_pos.mpr hθ) (.of_forall fun _ => le_rfl) ?_
  filter_upwards [eventually_ge_atTop o.a] with t ht
  exact ⟨0,hasDerivAt_const ..,by rw [abs_zero]; exact (o.rpos ht).le⟩

def elapsed (o : Orbit) (θ : ℝ) := primitive o.a (fun s => lapse o s θ)

theorem normal (h : Survey o C) (hθ : sin θ ≠ 0) (hτ : 0 < τ) (m : Device) :
    let E := m.events o (fun _ => θ)
    let F := m.value o (fun _ => θ) rest
    Rates E F (fun s => log (o.T s)) ∧
    Rates E F (fun s => log (log (τ/Summits.remaining (elapsed o θ) s))) := by
  have hs := causal h (fixed o hθ) (.of_forall rests) m
  have hd : ∀ᶠ t in atTop, HasDerivAt (elapsed o θ) (lapse o t θ) t :=
    (eventually_ge_atTop o.a).mono fun _ ht => primitive_deriv
      (fun _ hu => (dlapse (mem_Ici.mp hu) θ).continuousAt.continuousWithinAt) ht
  exact ⟨hs,fun u v hu hv B hl hh =>
    Summits.transfer (hs u v hu hv B hl hh) (normal_time h hτ hd)⟩

theorem speed (hg : Particle.Geodesic o γ V) (ht : 0 ≤ t) :
    ∃ v, HasDerivAt γ v t ∧ |v| ≤ o.R t := by
  have hu := hg.unit t ht
  have hp := o.rpos (hg.zero.le.trans ht)
  refine ⟨_, hg.angle _ ht,?_⟩
  rw [abs_mul,abs_of_pos hp]
  apply mul_le_of_le_one_right hp.le
  rw [abs_div,abs_of_pos hu.1,div_le_one hu.1]
  exact (Particle.Velocity.spatial hu).2.2.2.le

theorem flight (h : Survey o C) (hg : Particle.Geodesic o γ V)
    (hd : 0 < δ) (ha : ∀ᶠ t in atTop, δ ≤ |sin (γ t)|) (hτ : 0 < τ) (m : Device) :
    let E := m.events o γ
    let F := m.value o γ V
    Rates E F (fun s => log (o.T s)) ∧
    Rates E F (fun s => log (log (τ/Duration.left o γ V s))) := by
  have hs := causal h (Transits.path hd ha
    ((eventually_ge_atTop 0).mono fun _ => speed hg)) ((eventually_ge_atTop 0).mono hg.unit) m
  exact ⟨hs,fun u v hu hv B hl hh =>
    Summits.transfer (hs u v hu hv B hl hh) (flight_time h hτ hg)⟩

end
end Tidal.Chronicles
