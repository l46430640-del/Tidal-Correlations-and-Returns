import Tidal.Latitude.Events

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

variable {r : ℕ → ℝ} {P Q : ℕ → Prop} {E : Set ℝ} {A : ℝ → ℝ} {L : Bool → ℝ} {c : Bool}

theorem fixed_difference (h : ∀ᶠ i in atTop, Q i ↔ P i) :
    ∃ k : ℝ, ∀ᶠ n in atTop, Polarity.all Q n = Polarity.all P n + k := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  refine ⟨Polarity.all Q m-Polarity.all P m,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  induction n,hn using Nat.le_induction with
  | base => ring
  | succ n hn ih =>
    unfold Polarity.all at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    have he := hm n hn
    split_ifs <;> first | ring1 | tauto

def Frequency (E : Set ℝ) (A : ℝ → ℝ) (d : ℝ) :=
  ∀ᶠ t₀ in atTop, Tendsto (fun t => ((E ∩ Ico t₀ t).ncard:ℝ)/A t) atTop (𝓝 d)

theorem Lists.frequency (h : Lists a r P E) (hc : Polarity.Clocked a r A)
    (hf : ∀ N, Polarity.Law a N → Tendsto (fun s => Polarity.all P (N s)/s) atTop (𝓝 d)) :
    Frequency E A d := by
  have ht := hc.limit hf
  obtain ⟨_,_,hA,_⟩ := hc
  filter_upwards [h.enumeration] with t₀ h₀
  obtain ⟨k,hk⟩ := fixed_difference (h.late t₀)
  have he := ht.add (hA.const_div_atTop k)
  rw [add_zero] at he
  apply he.congr'
  have hs : Tendsto (Timing.index r) atTop atTop := by
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [eventually_gt_atTop (r i)] with t ht
    exact ((Timing.index_iff h.monotone h.diverges).mpr ht).le
  filter_upwards [hs.eventually hk] with t hh
  rw [h₀,hh,add_div]

theorem axis_signal (h : Pole c θ) (a : Train) (t : ℝ) :
    reading a t θ = reading a t (angle c) := by
  have ha := at_pole c
  have he : pose a.o t θ = pose a.o t (angle c) := by
    simp only [pose,(tilt_axis h.1 _).1,(tilt_axis ha.1 _).1,
      (tilt_axis h.1 _).2,(tilt_axis ha.1 _).2,h.2,ha.2]
  rw [reading,reading,signal,signal,he]

def measuredAt (a : Train) (θ L : ℝ) (B : Set ℝ) :=
  {t | Up a.o θ t L ∧ reading a t θ ∈ B}

theorem list (a : Train) (hL : ∀ c, 0 < L c) (hθ : Pole c θ) (B : Set ℝ) :
    Lists a (sample a L) (fun i => position a i = c ∧ readout a L i ∈ B)
      (measuredAt a θ (L c) B) := by
  refine ⟨localizes a L,?_⟩
  filter_upwards [recorded a hL,levels a L] with i hr hi
  refine ⟨fun _ => hi.1.arc.2.lt_of_ne fun he => hi.1.nz (by rw [he,(top a i).2]),?_⟩
  intro t ht
  rw [measuredAt,mem_ofPred_eq,hr _ _ _ hθ ht,axis_signal hθ]
  by_cases he : position a i = c
  · simp only [readout,direction,he,true_and]
    rw [@and_comm (reading a (sample a L i) (angle c) ∈ B) _]
    exact and_congr_right fun h => by rw [h]
  simp [he]

end
end Tidal.Latitude
