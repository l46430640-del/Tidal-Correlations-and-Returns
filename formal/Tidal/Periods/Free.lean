import Tidal.Periods.Arrival
import Tidal.Periods.Distance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
variable {E X I : Type} [AddCommGroup E] [TopologicalSpace E]
  [MeasureSpace E]
  [TopologicalSpace X] [MeasureSpace X] [InvolutiveNeg I]
  {π₀ : E → X} {D : Set E} {δ : I → E} {F : E → E}

open Pilot (Plane jump Deck)
open Scattering (Space)
open Transport
variable {P : ℝ} {s : Geometry.Model} {r : Replica.Reference} {T l : ℝ} {μ : Plane}

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

variable {g : Scattering.FinalGauge r.o r.offset} {w z : Space} {j : ℤ} {ξ : Plane}
  {P : ℝ}

def regularSet (s : Geometry.Model) (r : Replica.Reference)
    (g : Scattering.FinalGauge r.o r.offset) := mark s.P '' regular s r g

theorem invariant (h : Radial s r) (g : Scattering.FinalGauge r.o r.offset) (j : ℤ) (ξ : Plane)
    (z : Space) : rest s r g (translate s.P j ξ z) = rest s r g z := by
  have ha : r.angle (z.1.2 0+j • s.P) = r.angle (z.1.2 0)+j*(2*Real.pi) := by
    rw [Replica.Reference.angle,Replica.Reference.angle,zsmul_eq_mul,← h.period]
    ring
  have he (i) : s.b i (z.1.2 0+j • s.P) = s.b i (z.1.2 0) :=
    (s.initial.loop i).zsmul j _
  simp only [zsmul_eq_mul] at ha he
  simp [rest,translate,Marked.pairing,final,Scattering.FinalGauge.first,ha,he]

theorem criterion (h : Radial s r) :
    mark s.P z ∈ regularSet s r g ↔ z ∈ regular s r g := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨i,rfl⟩ := ((full s.P).fibers ..).mp he
    have ht : x+lattice s.P i = translate s.P i.1.2.1 (turns i.2) x :=
      Prod.ext (Prod.ext (add_zero _) rfl) rfl
    rw [ht]
    change rest s r g _ ≠ 0
    rwa [invariant h]
  exact fun hz => ⟨z,hz,rfl⟩

variable (h : Radial s r) (hw : Optical.Travel r.o l)
include h hw

theorem unique (hz : finish s z ∈ regular s r g) (he : mark s.P (finish s z) =
    mark s.P (finish s w)) : mark s.P z = mark s.P w := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  obtain ⟨i,hi⟩ := ((full s.P).fibers ..).mp he.symm
  rw [← respects (h.finish_deck hw)] at hi
  obtain ⟨_,_,hb,_⟩ := h.diffeo hw g
  rw [hb.2.1 hz (show w+lattice s.P i ∈ finish s ⁻¹' regular s r g by
    rwa [mem_preimage,← hi]) hi,(full s.P).shifted]

theorem inverse_local (hz : z ∈ regular s r g) :
    fullMap s.P (back s) (mark s.P z) = mark s.P (back s z) := by
  let a := Function.invFun (mark s.P) (mark s.P z)
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  have ha : mark s.P a = mark s.P z := Function.invFun_eq ((full s.P).onto _)
  have hi (v : Space) : finish s (back s v) = v := Function.invFun_eq (h.onto hw v)
  exact (unique h hw (z := back s z) (w := back s a) (g := g)
    (by rwa [hi]) (by rw [hi,hi,ha])).symm

theorem bijective (g : Scattering.FinalGauge r.o r.offset) :
    let Ω := regularSet s r g
    let M := fullMap s.P (finish s)
    IsOpen Ω ∧ IsOpen (M ⁻¹' Ω) ∧ BijOn M (M ⁻¹' Ω) Ω := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  have ho := (full s.P).openMap _ (regular_open s r g)
  obtain ⟨he,hc,hf,_⟩ := arrival h hw
  refine ⟨ho,ho.preimage hc,⟨mapsTo_preimage ..,?_,?_⟩⟩
  · intro x hx y _ hxy
    obtain ⟨z,rfl⟩ := (full s.P).onto x
    obtain ⟨w,rfl⟩ := (full s.P).onto y
    rw [mem_preimage,he,criterion h] at hx
    rw [he,he] at hxy
    exact unique h hw hx hxy
  intro y hy
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨x,hy,rfl⟩

theorem compact_inverse {K : Set (Phase s.P)} (hk : IsCompact K) (hs : K ⊆ regularSet s r g) :
    TendstoUniformlyOn (fun T => fullMap s.P (inverse s T)) (fullMap s.P (back s)) atTop K := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  obtain ⟨S,hS,rfl⟩ := compact hk
  have he := h.inverse_regular hw g hS (fun z hz => (criterion h).mp (hs ⟨z,hz,rfl⟩))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop s.A,Metric.tendstoUniformlyOn_iff.mp he ε hε]
    with T ht hT y hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨f,hf,_⟩ := h.finite_homeo ht
  have hd : DeckMap s.P (inverse s T) := (flow_deck ht).inverse (hf ▸ f.bijective)
  rw [inverse_local h hw ((criterion h).mp (hs ⟨x,hx,rfl⟩)),fullMap,
    (full s.P).commutes (respects hd)]
  exact (bounds ..).1.trans_lt (hT x hx)

end
end Tidal.Periods
