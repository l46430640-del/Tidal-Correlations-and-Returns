import Tidal.Precision.Recovery

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

open Flux
open scoped Filter

variable {ι : Type} {l : Filter ι} {b : Train} {a : Mark} {p : ℝ → Plane}
  {C δ : ℝ} {t : ι → ℝ} {j : ι → ℕ} {W : ι → Mat} {T : ι → ℝ}

def Certifies (W : Mat) (ε c T : ℝ) : Prop :=
  ∀ N : Mat, allowed W N ε → invariant N ≠ 0 ∧ ‖special N-special W‖ ≤ exp (-(c*Xi T))

def Resilient (l : Filter ι) (T : ι → ℝ) (W : ι → Mat) :=
  ∀ ε > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ i in l, Certifies (W i) ε c (T i)

private theorem selected (r : Series b p C δ l j t) (w : Traveller b.o a p C)
    {ε : ℝ} (hε : 0 < ε) (hn : ∀ᶠ i in l, allowed (imageAt b a p (t i)) (W i) ε) :
    ∃ c > (0:ℝ), ∀ᶠ i in l, invariant (W i) ≠ 0 ∧
      ‖special (W i)-special (imageAt b a p (t i))‖ ≤ exp (-(c*Xi (b.o.T (t i)))) := by
  have hs : ∀ᶠ i in l, invariant (W i) ≠ 0 := by
    apply ultra
    intro u hu
    have v := visit ((forward r.late).mono_left hu) (r.wide.filter_mono hu)
    exact (recovery w v (r.event.filter_mono hu) hε (hn.filter_mono hu)).1
  have hh : Accurate l (fun i => b.o.T (t i))
      (fun i => ‖special (W i)-special (imageAt b a p (t i))‖ + 1) := by
    apply accurate (forward r.late) r.wide
    intro s hu v
    simp only [add_sub_cancel_right]
    exact (recovery w v (r.event.filter_mono hu) hε (hn.filter_mono hu)).2
  obtain ⟨c,hc,he⟩ := hh
  simp only [add_sub_cancel_right,abs_of_nonneg (norm_nonneg _)] at he
  exact ⟨c,hc,hs.and he⟩

/-- The error exponent and starting point work simultaneously for
all reports, including reports chosen after seeing the exact record. -/
theorem resilient (r : Series b p C δ l j t) (w : Traveller b.o a p C) :
    Resilient l (fun i => b.o.T (t i)) (fun i => imageAt b a p (t i)) := by
  intro ε hε
  let U := {x : ι × Mat | allowed (imageAt b a p (t x.1)) x.2 ε}
  let L := comap Prod.fst l ⊓ 𝓟 U
  have ht : Tendsto Prod.fst L l := tendsto_comap.mono_left inf_le_left
  have hh : Series b p C δ L (j ∘ Prod.fst) (t ∘ Prod.fst) :=
    ⟨r.controlled,r.late.comp ht,ht.eventually r.arc,r.positive,ht.eventually r.buffer,
      ht.eventually r.event⟩
  obtain ⟨c,hc,he⟩ := selected (W := Prod.snd) hh w hε
    (eventually_inf_principal.mpr (.of_forall fun _ h => h))
  rw [eventually_inf_principal,eventually_comap] at he
  exact ⟨c,hc,he.mono fun i hi N hn => hi (i,N) rfl hn⟩

theorem geodesic_resilient {θ : ℝ → ℝ} {v : ℝ → Velocity} {c : ℝ} (hv : Geodesic b.o θ v)
    (r : Series b (Particle.reduce b.o θ v) C δ l j t)
    (hm : moving b.o c (θ 0) (v 0)) :
    Resilient l (fun i => b.o.T (t i)) (fun i => Instant.matrix b.o θ v (t i)) := by
  intro ε hε
  obtain ⟨d,hd,he⟩ := resilient r (represent r.controlled.tail hv hm) ε hε
  refine ⟨d,hd,?_⟩
  filter_upwards [r.arc,he] with i hi hh
  rw [← image_eq hv c (hv.zero.ge.trans (active hi))]
  exact hh

end
end Tidal.Precision
