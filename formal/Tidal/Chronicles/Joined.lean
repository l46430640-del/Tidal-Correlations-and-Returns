import Tidal.Chronicles.Poles
import Tidal.Chronicles.Cut

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

open Latitude
variable {A L : Bool → ℝ}


def union (o : Orbit) (A L : Bool → ℝ) :=
  {t | ∃ c, t ∈ level o (A c) (L c)}

def side (o : Orbit) (A L : Bool → ℝ) (t : ℝ) : Bool :=
  if t ∈ level o (A false) (L false) then false else true

def joined (o : Orbit) (A L : Bool → ℝ) (t : ℝ) :=
  poleReading o (A (side o A L t)) t

namespace Origin
variable (e : Origin o C d a x J) (hp : ∀ c, Pole c (A c)) (hl : ∀ c, 0 < L c)
include e hp hl

theorem level_time :
    ∀ᶠ i in atTop, ∀ t ∈ arc a i, ∀ c, t+d ∈ level o (A c) (L c) ↔
      position a i = c ∧ t = sample a L i := by
  filter_upwards [recorded a hl,Transits.tail a (eventually_ge_atTop 0)] with i hi ht t hu c
  exact (uphill e.later (ht _ hu) (hp c) _).symm.trans (hi _ _ t (hp c) hu)

theorem assigns :
    ∀ᶠ i in atTop, side o A L (sample a L i+d) = position a i ∧
      joined o A L (sample a L i+d) = readout a L i := by
  filter_upwards [e.level_time hp hl,Transits.tail a (eventually_ge_atTop 0)] with i hi ht
  have hu := localizes a L i
  have hc : side o A L (sample a L i+d) = position a i := by
    rw [side,hi _ hu]
    cases position a i <;> simp
  refine ⟨hc,?_⟩
  rw [joined,hc,← decoder e.later (ht _ hu),axis_signal (hp _)]
  rfl

theorem dual : Live a d (sample a L) (union o A L) (joined o A L) := by
  refine ⟨localizes a L,fun b hb => ?_,?_⟩
  · filter_upwards [e.assigns hp hl,measured e.control L b hb] with i hi hv
    change |joined o A L (sample a L i+d)-_| ≤ _
    rwa [hi.2]
  filter_upwards [e.level_time hp hl,levels a L] with i hi hh
  refine ⟨hh.1.arc.2.lt_of_ne fun he => hh.1.nz (by rw [he,(Pulse.top a i).2]),?_⟩
  intro t ht
  change (∃ c, t+d ∈ level o (A c) (L c)) ↔ _
  exact ⟨fun ⟨c,h⟩ => ((hi _ ht c).mp h).2,
    fun h => ⟨position a i,(hi _ ht _).mpr ⟨rfl,h⟩⟩⟩

end Origin

end
end Tidal.Chronicles
