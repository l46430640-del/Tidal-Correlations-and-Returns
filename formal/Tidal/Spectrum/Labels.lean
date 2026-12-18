import Tidal.Spectrum.Physical
import Tidal.Matrix.Intersect

open Set Filter Topology Real
namespace Tidal.Spectral
noncomputable section
open Turn Tidal.Frame Residue Tides
open scoped Classical

/-! A splitting lifts through the residue map including multiplicities.
No choice of smooth eigenvalue branches or lower bound on the gaps
is needed. -/

open Pencil

variable {ι : Type} {s : Scale ι} {I J F G U : ι → ℂ} {x y z a b : Z s.K}

theorem read_root (hi : CRead s I x) (hj : CRead s J y)
    (hr : ∀ᶠ i in s.u, Root (I i) (J i) (F i)) : ∃ z, CRead s F z := by
  obtain ⟨_,hu,_⟩ := hi.norm
  obtain ⟨_,hv,_⟩ := hj.norm
  obtain ⟨_,hh⟩ := bounded (((Read.one s).add hu).add hv) (f := fun i => ‖F i‖)
    (hr.mono fun i h => by rw [abs_of_nonneg (norm_nonneg _)]; exact h.bound)
  exact CRead.of_norm hh

def Ordered (I J : ι → ℂ) (s : Scale ι) (x y z : Z s.K) :=
  ∃ f g u, (∀ i, Split (I i) (J i) (f i) (g i) (u i)) ∧
    CRead s f x ∧ CRead s g y ∧ CRead s u z

theorem last_two (hi : CRead s I (pair x y))
    (h : ∀ i, Split (I i) (J i) (F i) (G i) (U i))
    (hf : CRead s F x) (hg : CRead s G a) (hu : CRead s U b) :
    Ordered I J s x y (-(x+y)) := by
  have hsum := ((hf.add hg).add hu).eq (CRead.zero s) (.of_forall fun i => (h i).sum)
  have hp := (((hf.mul hg).add (hg.mul hu)).add (hu.mul hf)).neg.eq hi
    (.of_forall fun i => (h i).pair)
  have hd : (a-y)*(b-y) = 0 := by
    unfold pair at hp
    linear_combination -hp - (x+y)*hsum
  rcases mul_eq_zero.mp hd with he | he
  · rw [sub_eq_zero.mp he] at hg hsum
    rw [show b = -(x+y) by linear_combination hsum] at hu
    exact ⟨F,G,U,h,hf,hg,hu⟩
  rw [sub_eq_zero.mp he] at hu hsum
  rw [show a = -(x+y) by linear_combination hsum] at hg
  exact ⟨F,U,G,fun i => (h i).flip,hf,hu,hg⟩

theorem lift_split (hi : CRead s I (pair x y)) (hj : CRead s J (Pencil.prod x y)) :
    Ordered I J s x y (-(x+y)) := by
  choose f g u h using fun i => split (I i) (J i)
  obtain ⟨r,hf⟩ := read_root hi hj (.of_forall fun i => (h i).left)
  obtain ⟨v,hg⟩ := read_root hi hj (.of_forall fun i => (h i).mid)
  obtain ⟨w,hu⟩ := read_root hi hj (.of_forall fun i => (h i).right)
  have hs := ((hf.add hg).add hu).eq (CRead.zero s) (.of_forall fun i => (h i).sum)
  have hp := (((hf.mul hg).add (hg.mul hu)).add (hu.mul hf)).neg.eq hi
    (.of_forall fun i => (h i).pair)
  have hq := ((hf.mul hg).mul hu).eq hj (.of_forall fun i => (h i).prod)
  have hd : (x-r)*(x-v)*(x-w) = 0 := by
    unfold pair at hp
    unfold Pencil.prod at hq
    linear_combination -x^2*hs - x*hp - hq
  rcases mul_eq_zero.mp hd with he | he
  · rcases mul_eq_zero.mp he with he | he
    · rw [← sub_eq_zero.mp he] at hf
      exact last_two hi h hf hg hu
    rw [← sub_eq_zero.mp he] at hg
    exact last_two hi (fun i => (h i).cycle) hg hu hf
  rw [← sub_eq_zero.mp he] at hu
  exact last_two hi (fun i => (h i).cycle.cycle) hu hf hg

end
end Tidal.Spectral
