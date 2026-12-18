import Tidal.Rigidity.Witness
import Tidal.Domain.Along
import Tidal.Boost.Orthogonal

open Set Filter Topology Real
namespace Tidal.Rigidity
noncomputable section
open scoped Classical
open Turn Tidal.Frame
open Tides

/-! The trace is observer independent. Rank two occurs in
arbitrarily small protected neighborhoods in the common spacetime. -/

variable {o : Orbit} {x : Base} {A c t : ℝ}
  {θ : ℝ → ℝ} {M : Domain.Solution A}

theorem observed {v : Particle.Velocity} (hv : v.unit) (x : Base) :
    Matrix.trace (Boost.rest (pose o x.1 x.2) (lapse o x.1 x.2) v ^ 2) = scalar o x := by
  rw [Boost.rest,sq,← mul_assoc,← mul_assoc,mul_assoc _ _ (Boost.matrix v),
    Boost.orthogonal hv,mul_one,Matrix.trace_mul_cycle]
  simp only [← mul_assoc,Boost.orthogonal hv,one_mul,scalar,sq]

def region (M : Domain.Solution A) (o : Orbit) (c : ℝ) :=
  interior (active o ∩ {p : Base | M.field (o.T p.1,p.2) = Domain.radial o c p})

theorem covers (h : Domain.patch M o c θ) (ht : o.a < t) : (t,θ t) ∈ region M o c := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(opened o).mem_nhds (show (t,θ t) ∈ active o from ht),h _ ht.le]
    with p hp he using ⟨hp,he (le_of_lt hp)⟩

theorem restrict (M : Domain.Solution A) (o : Orbit) (c : ℝ) :
    Rank (region M o c) (fun p => (scalar o p).re) (fun p => (scalar o p).im) := by
  obtain ⟨V,hv,ho,hd,hr⟩ := inhomogeneous o
  refine ⟨region M o c ∩ V,inter_subset_left,isOpen_interior.inter ho,?_,
    fun x hx => hr x hx.2⟩
  intro x hx
  rw [mem_closure_iff_frequently]
  have h₁ : ∀ᶠ y in 𝓝 x, y ∈ region M o c := isOpen_interior.mem_nhds hx
  have h₂ := mem_closure_iff_frequently.mp (hd (interior_subset hx).1)
  exact (h₂.and_eventually h₁).mono fun _ h => ⟨h.2,h.1⟩

theorem rank_in (h : Domain.patch M o c θ) (ht : o.a < t) :
    ∃ᶠ x : Base in 𝓝 (t,θ t), x ∈ region M o c ∧
      LinearIndependent ℝ
        ![fderiv ℝ (fun p => (scalar o p).re) x,fderiv ℝ (fun p => (scalar o p).im) x] := by
  obtain ⟨_,hv,_,hd,hr⟩ := restrict M o c
  exact (mem_closure_iff_frequently.mp (hd (covers h ht))).mono fun x hx =>
    ⟨hv hx,hr x hx⟩

end
end Tidal.Rigidity
