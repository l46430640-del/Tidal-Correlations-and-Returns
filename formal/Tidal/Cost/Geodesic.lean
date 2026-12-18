import Tidal.Cost.Reconstruction

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data Flux

variable {ι : Type} {l : Filter ι} {s : Scale ι} {b : Train}
  {t : ι → ℝ} {j : ι → ℕ} {C δ : ℝ} {p : ℝ → Plane} {a : Mark}
variable {o : Orbit} {V M : ι → Mat}

def Reads (l : Filter ι) (o : Orbit) (t : ι → ℝ) (M : ι → Mat) :=
  ∃ K > 0, ∀ᶠ i in l, Resolves (M i) (o.T (t i)) (log (o.φ (t i))) (K*log (o.T (t i)))

theorem both (g : Series b p C δ l j t) (w : Traveller b.o a p C) :
    Reads l b.o t (fun i => imageAt b a p (t i)) := by
  obtain ⟨J,hJ,hj⟩ := absolute g w
  obtain ⟨K,hK,hk⟩ := price g w
  refine ⟨J+K,by positivity,?_⟩
  filter_upwards [hj,hk] with i h₁ h₂
  let M := imageAt b a p (t i)
  have hw := h₁.1.trans_le (clearance_le M)
  have he : log (clearance M) = log (Precision.radius M) + log (weight M) :=
    log_mul h₂.1.ne' hw.ne'
  have h₃ := h₁.2
  have h₄ := h₂.2
  rw [abs_le] at h₃ h₄
  refine ⟨h₁.1,?_,?_⟩
  · rw [area,abs_le]
    constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2]
  rw [twist,abs_le]
  dsimp [M] at he
  constructor <;> linarith only [he,h₃.1,h₃.2,h₄.1,h₄.2]

theorem Reads.congr (h : Reads l o t M)
    (he : ∀ᶠ i in l, Precision.radius (V i) = Precision.radius (M i) ∧
      power (V i) = power (M i)) : Reads l o t V := by
  obtain ⟨K,hK,hk⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,he] with i hi hh
  exact ⟨by rw [clearance,Optics.weight,hh.1,hh.2]; exact hi.valid,by
    rw [area,clearance,Optics.weight,hh.1,hh.2]
    exact hi.clock,by
    rw [twist,clearance,Optics.weight,hh.1,hh.2]
    exact hi.field⟩

theorem geodesic {θ : ℝ → ℝ} {v : ℝ → Velocity} {c : ℝ} (hv : Geodesic b.o θ v)
    (r : Series b (Particle.reduce b.o θ v) C δ l j t)
    (hm : moving b.o c (θ 0) (v 0)) :
    Reads l b.o t (fun i => matrix b.o θ v (t i)) := by
  refine (both r (represent r.controlled.tail hv hm)).congr ?_
  filter_upwards [r.arc] with i hi
  have hh := (image_eq hv c (hv.zero.ge.trans (active hi))).symm
  exact ⟨congrArg Precision.radius hh,congrArg power hh⟩

end
end Tidal.Cost
