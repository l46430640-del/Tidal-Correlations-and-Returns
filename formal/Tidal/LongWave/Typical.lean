import Tidal.LongWave.Safe

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongWave
noncomputable section
open scoped NNReal

open Real Turn Flux
open scoped ENNReal
variable {C L a b t v u s d h r q T : ℝ} {o : Orbit} {x : State} {K : Set State}
  {i k m : ℕ}
variable {δ : ℝ}
open Selection Generic Pulse Letter BianchiIX

theorem phase_transfer {P : ℝ → Prop} (hp : ∀ᵐ y ∂Tidal.phase, P y) :
    ∀ᵐ x ∂volume, Active x → TypicalTail P x := by
  choose A hA using fun C : ℕ => eventually_atTop.1 (eligible C)
  filter_upwards [typical_ae,ae_all_iff.mpr fun C => hits_ae
    (P := fun x => A C ≤ x 0 → x ∈ domain C → P (angle x)) (aesection hp (hA C))]
      with x hs hh ha
  obtain ⟨C,hC,h⟩ := flow_tail hs ha
  refine ⟨C,hC,?_⟩
  filter_upwards [of_tail ha hC h,(diverge ha).eventually (eventually_ge_atTop (A C)),
    eventually_ge_atTop (0:ℝ)] with t hd ht ht'
  exact ⟨hd,hA C _ ht,fun hz => hh C t ht' hz ht hd⟩

theorem recurrence :
    ∀ᵐ x ∂volume, Active x → ∃ C : ℝ, Recurs x C := by
  have hg : ∀ᵐ z ∂Tidal.phase, Standard (gaussMap z) :=
    volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
      (measurePreserving_gaussMap.quasiMeasurePreserving.ae
        (gaussMeasure_absolutelyContinuous.ae_le standard))
  filter_upwards [phase_transfer (visit_ae.and hg),ae_all_iff.mpr fun C : ℕ =>
    hits_ae (populated C)] with x h₀ h₁ ha
  obtain ⟨C,_,hr⟩ := often ha (h₀ ha)
    (fun c t ht => h₁ c t (zero_le_one.trans ht))
  exact ⟨_,hr⟩

theorem later (hr : Recurs x C) (hs : 0 ≤ s) : Recurs (flow s x) C := by
  intro R
  obtain ⟨t,u,σ,l,ht,hu,h⟩ := hr (max 1 R+s)
  have hh := le_max_left (1:ℝ) R
  have hh' := le_max_right (1:ℝ) R
  refine ⟨t-s,u,σ,l,by linarith,by linarith,by linarith,?_,h.family,h.member,h.law⟩
  rw [← flow_add x (by linarith : 0 ≤ t-s) hs,sub_add_cancel,h.same]

def Ready (δ : ℝ) (x : State) :=
  Active x ∧ Balanced δ x ∧ ∃ C, Recurs x C

theorem Ready.shift (h : Ready δ x) (hs : 0 ≤ s) : Ready δ (flow s x) := by
  obtain ⟨o,h0,he⟩ := exists_orbit h.1
  refine ⟨?_,h.2.1.later hs,h.2.2.imp fun _ hr => later hr hs⟩
  rw [path h0 he hs]
  exact active_chart h0 hs

theorem Ready.survey (h : Ready δ x) :
    ∃ o : Orbit, ∃ C, Survey o C ∧ State.chart o 0 = x := by
  obtain ⟨o,h0,he⟩ := exists_orbit h.1
  obtain ⟨C,hr⟩ := h.2.2
  exact ⟨o,C,⟨h0,he.symm ▸ hr⟩,he⟩

theorem select (hK : MeasurableSet K) (hw : Wandering K) (hc : 1 ≤ C)
    (hl : 1 ≤ L) (hd : 16 ≤ δ*L)
    (hx : ∀ x ∈ K, Active x ∧ L*width m ≤ x 0 ∧ State.h x ≤ C ∧ threshold m ≤ State.n x)
    (hv : ENNReal.ofReal (2*(cost C L*(1/2)^m)) < volume K) :
    ∃ x ∈ K, Ready δ x := by
  by_contra! hn
  apply ((bound hK hw hc hl m).trans_lt hv).not_ge
  apply measure_mono_ae
  filter_upwards [recurrence] with x hh hx'
  by_contra he
  obtain ⟨ha,ht,hu,hv'⟩ := hx x hx'
  exact hn x hx' ⟨ha,safe ha hc hl hd ht hu hv' (fun t h' h => he ⟨hx',t,h',h⟩),hh ha⟩

end
end Tidal.LongWave
