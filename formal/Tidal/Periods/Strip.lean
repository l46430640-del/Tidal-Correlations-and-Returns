import Tidal.Periods.Arrival
import Tidal.Periods.Distance
import Tidal.Transport.Sharp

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

variable (h : Radial s r) (hw : Optical.Travel r.o l)
include h hw

theorem local_uniform :
    TendstoLocallyUniformly (fun T => fullMap s.P (flow s T)) (fullMap s.P (finish s)) atTop := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨S,hS,rfl⟩ := compact hK
  have he := tendstoLocallyUniformly_iff_forall_isCompact.mp (h.forward hw) _ hS
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop s.A,Metric.tendstoUniformlyOn_iff.mp he ε hε]
    with T ht hT y hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [(arrival h hw).1,(finite h ht).1]
  exact (bounds ..).1.trans_lt (hT x hx)

theorem sharp {M : ℝ} (hM : 0 ≤ M) :
    TendstoUniformlyOn (fun T => fullMap s.P (flow s T)) (fullMap s.P (finish s)) atTop
      {y | |y.1.1 0| ≤ M} ↔ ∀ x y, s.b 1 x = s.b 1 y := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  constructor
  · intro he
    by_contra hn
    obtain ⟨T,⟨ht,hv⟩,hu⟩ := (((eventually_ge_atTop s.A).and (h.unbounded hw hn)).and
      (Metric.tendstoUniformlyOn_iff.mp he 1 one_pos)).exists
    obtain ⟨z,hz,hb⟩ := hv 1
    have hs : |z.1.1 0| ≤ M := by rwa [hz,abs_zero]
    have hp := hu (mark s.P z) hs
    rw [dist_comm,(finite h ht).1,(arrival h hw).1] at hp
    exact hb.not_ge (le_of_lt ((bounds s.P _ _).2.trans_lt hp))
  intro hc
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop s.A,
    Metric.tendstoUniformlyOn_iff.mp (h.uniform_strip hw hc M) ε hε] with T ht hv y hy
  obtain ⟨z,rfl⟩ := (full s.P).onto y
  rw [(arrival h hw).1,(finite h ht).1]
  exact (bounds ..).1.trans_lt (hv z hy)

theorem backward (hi : ∀ a, Function.Injective (Liouville.endpoint r.o a)) :
    TendstoLocallyUniformly (fun T => fullMap s.P (inverse s T)) (fullMap s.P (back s)) atTop := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  obtain ⟨e,he,_⟩ := h.homeomorphism hw hi
  have hb : DeckMap s.P (back s) :=
    (h.finish_deck hw).inverse (he ▸ e.bijective)
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨S,hS,rfl⟩ := compact hK
  have he := tendstoLocallyUniformly_iff_forall_isCompact.mp (h.backward hw hi).1 _ hS
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop s.A,Metric.tendstoUniformlyOn_iff.mp he ε hε]
    with T ht hT y hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨f,hf,_⟩ := h.finite_homeo ht
  have hd : DeckMap s.P (inverse s T) := (flow_deck ht).inverse (hf ▸ f.bijective)
  rw [fullMap,fullMap,(full s.P).commutes (respects hb),(full s.P).commutes (respects hd)]
  exact (bounds ..).1.trans_lt (hT x hx)

end
end Tidal.Periods
