import Tidal.Optics.Star

open Set Filter Topology Real
namespace Tidal.Optics
noncomputable section
open Turn Tidal.Frame Tides Particle Spectral Residue
open scoped Matrix Classical

/-! Switch the distinguished eigenvalue, not the clock.
At the negative cut the two longer sides agree. -/

def chosen {R : Type} (low : Bool) (a b : R) := if low then b else a
def mate {R : Type} (low : Bool) (a b : R) := if low then a else b

theorem options {R : Type} (low : Bool) (a b : R) :
    chosen low a b = a ∧ mate low a b = b ∨ chosen low a b = b ∧ mate low a b = a := by
  cases low <;> simp [chosen,mate]

theorem shortest {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {H P h z q k a b : F} (e : Sweep H P q k a b) (hu : h^2+z^2 = 1)
    (hc : (point H P h z).re = Pencil.center a b a) :
    ns (side H P h z b) < ns (leading H P h z a b) := by
  have he := e.circle (e.radius_eq hu)
  let m := Pencil.mu a b (point H P h z)
  have hh : ns (1+m) = ns m := he.tests.1.mpr hc
  have hw : side H P h z a = m*side H P h z b := by
    rw [side,side,mul_left_comm m,show m = Pencil.mu a b (point H P h z) from rfl,
      Pencil.mu,div_mul_cancel₀ _ he.base]
  have hm : leading H P h z a b = (-1)*(1+m)*side H P h z b := by
    rw [leading,hw]; ring
  apply (third_gap e hu).trans_eq
  rw [hm,hw,map_mul,map_mul,map_mul,hh,show ns (-1 : Z F) = 1 by simp,one_mul]

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b : s.K}

theorem selectStar (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (hz : z ≠ 0) (low : Bool) (he : (point H P h z).re = Pencil.center a b (mate low a b)) :
    ∃ f g u, (∀ᶠ i in s.u, Star (A (r i)) (f i) (g i) (u i) low) ∧
      CRead s f (leading H P h z a b) ∧
      CRead s g (side H P h z (mate low a b)) ∧ CRead s u (side H P h z (chosen low a b)) := by
  cases low
  · exact ordered m e hz he
  obtain ⟨f,g,u,hd,hf,hg,hu⟩ := modes m e
  change CRead s f (leading H P h z a b) at hf
  refine ⟨f,u,g,?_,hf,hu,hg⟩
  filter_upwards [read_simple hf hg hu (distinct e m.unit_sq hz),
    read_lt hg hf (shortest e m.unit_sq he),read_lt hg hu (third_gap e m.unit_sq)]
    with i hs h₁ h₂
  refine ⟨?_,⟨hs.xz,hs.xy,hs.yz.symm⟩,neg_lt_neg h₁,neg_lt_neg h₂⟩
  intro w
  exact (affine (hd i) w).trans (or_congr Iff.rfl or_comm)

end
end Tidal.Optics
