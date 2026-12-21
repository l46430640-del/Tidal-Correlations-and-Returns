import Tidal.Rest.Regime

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Sundial
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux
open scoped Classical Filter
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {v : ℝ → Velocity}
  {x C L B K δ t u c : ℝ} {i k : ℕ} {J : ℕ → ℕ}

abbrev Point := ℕ × ℝ × ℝ

def Measured (a : Train) (γ : ℝ → ℝ) (δ : ℝ) (i : ℕ) (t : ℝ) :=
  t ∈ arc a i ∧ δ ≤ |sin (γ t)| ∧ event (body a γ t)

def past (a : Train) (γ : ℝ → ℝ) (δ : ℝ) :=
  comap Prod.fst atTop ⊓ 𝓟 {p : Point | Measured a γ δ p.1 p.2.1 ∧ crest a p.1 ≤ p.2.2}

theorem all {P : Point → Prop} (h : ∀ᶠ p in past a γ δ, P p) :
    ∀ᶠ i in atTop, ∀ t, Measured a γ δ i t → ∀ u ≥ crest a i, P (i,t,u) := by
  rw [past,eventually_inf_principal,eventually_comap] at h
  exact h.mono fun i hi t ht u hu => hi (i,t,u) rfl ⟨ht,hu⟩

def start (p : Point) := p.2.1
def stop (p : Point) := p.2.2

theorem observation :
    ∀ᶠ p in past a γ δ, Measured a γ δ p.1 (start p) ∧ crest a p.1 ≤ stop p :=
  eventually_inf_principal.mpr (.of_forall fun _ hp => hp)

theorem series (ha : Controlled a C) (hd : 0 < δ) (p : ℝ → Particle.Sky.Plane) :
    Series a p C δ (past a (fun t => p t 0) δ) Prod.fst start := by
  have ht : Tendsto Prod.fst (past a (fun t => p t 0) δ) atTop :=
    tendsto_comap.mono_left inf_le_left
  exact ⟨ha,(a.diverges.comp (tendsto_sub_atTop_nat 1)).comp ht,
    observation.mono fun _ hp => hp.1.1,hd,observation.mono fun _ hp => hp.1.2.1,
    observation.mono fun _ hp => hp.1.2.2⟩

theorem falling (ha : Controlled a C) (hd : 0 < δ)
    (hv : Geodesic a.o γ v) (c : ℝ) :
    Rest.Prediction (past a γ δ) a.o γ v start stop (moving a.o c (γ 0) (v 0)) :=
  Rest.geodesic hv (series ha hd (Particle.reduce a.o γ v))
    (observation.mono fun _ hp => hp.2) c

theorem static_clock (ha : Controlled a C) (hd : 0 < δ) (hz : a.o.a = 0) (x : ℝ) :
    Rest.Prediction (past a (fun _ => x) δ) a.o (fun _ => x) (fun _ => Rest.still)
      start stop False :=
  Rest.normal hz (series ha hd (fun _ => ![x,0])) (observation.mono fun _ hp => hp.2)

end
end Tidal.Sundial
