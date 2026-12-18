import Tidal.Optics.Weights

open Set Filter Topology Real
namespace Tidal.Optics
noncomputable section
open Turn Tidal.Frame Tides Particle Spectral Residue
open scoped Matrix Classical

/-! Transport in the algebra of complex matrices. -/

def MRead {ι : Type} (s : Scale ι) (m : ι → Mat) (X : Three (Z s.K)) :=
  ∀ i j, CRead s (fun t => m t i j) (X i j)

variable {ι : Type} {s : Scale ι}
  {m n : ι → Mat} {X Y : Three (Z s.K)}
  {f g u : ι → ℂ} {x y z : Z s.K}

namespace MRead

theorem one (s : Scale ι) : MRead s (fun _ => 1) 1 := by
  intro i j
  by_cases he : i = j
  · subst j
    simpa only [Matrix.one_apply_eq] using CRead.one s
  simpa only [Matrix.one_apply_ne he] using CRead.zero s

theorem congr (h : MRead s m X) (he : m =ᶠ[s.u] n) : MRead s n X :=
  fun i j => (h i j).congr (he.mono fun _ hh => congrArg (fun a : Mat => a i j) hh)

theorem transpose (h : MRead s m X) : MRead s (fun t => (m t)ᵀ) Xᵀ :=
  fun i j => h j i

theorem sub (h : MRead s m X) (k : MRead s n Y) :
    MRead s (fun t => m t-n t) (X-Y) := fun i j => (h i j).sub (k i j)

theorem smul (h : MRead s m X) (a : CRead s f x) :
    MRead s (fun t => f t • m t) (x • X) := fun i j => a.mul (h i j)

theorem mul (h : MRead s m X) (k : MRead s n Y) :
    MRead s (fun t => m t*n t) (X*Y) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  exact ((h i 0).mul (k 0 j)).add
    (((h i 1).mul (k 1 j)).add ((h i 2).mul (k 2 j)))

theorem projector (h : MRead s m X) (hf : CRead s f x) (hg : CRead s g y)
    (hu : CRead s u z) (hs : Simple x y z) :
    MRead s (fun t => pol (m t) (f t) (g t) (u t)) (pol X x y z) := by
  have hi := (CRead.one s).div ((hf.sub hg).mul (hf.sub hu))
    (mul_ne_zero (sub_ne_zero.mpr hs.xy) (sub_ne_zero.mpr hs.xz))
  simp only [one_div] at hi
  exact ((h.sub ((one s).smul hg)).mul (h.sub ((one s).smul hu))).smul hi

end MRead

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def total (X : Three (Z R)) := ∑ i, ∑ j, ns (X i j)
def electric (m : Mat) := ∑ i, ∑ j, (m i j).re^2
def magnetic (m : Mat) := ∑ i, ∑ j, (m i j).im^2

theorem sums {f : ι → Fin 3 → Fin 3 → ℝ} {x : Fin 3 → Fin 3 → s.K}
    (h : ∀ i j, Read s (fun t => f t i j) (x i j)) :
    Read s (fun t => ∑ i, ∑ j, f t i j) (∑ i, ∑ j, x i j) := by
  have hh (i) : Read s (fun t => ∑ j, f t i j) (∑ j, x i j) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact (h i 0).add ((h i 1).add (h i 2))
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hh ⊢
  exact (hh 0).add ((hh 1).add (hh 2))

theorem MRead.power (h : MRead s m X) :
    Read s (fun i => power (m i)) (total X) :=
  sums (f := fun t i j => Complex.normSq (m t i j)) (fun i j => (h i j).normSq)

theorem MRead.weight {a : s.K} (h : MRead s m X) (ha : 0 ≤ a) (he : total X = a^2) :
    Read s (fun i => weight (m i)) a := by
  obtain ⟨b,hb,hb',hh⟩ := h.power.sqrt (.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  rwa [← (sq_eq_sq₀ hb' ha).mp (hh.trans he)]

theorem MRead.electric (h : MRead s m X) :
    Read s (fun i => electric (m i)) (∑ i, ∑ j, (X i j).re^2) :=
  sums (f := fun t i j => (m t i j).re^2) (fun i j => (h i j).re.pow 2)

theorem MRead.magnetic (h : MRead s m X) :
    Read s (fun i => magnetic (m i)) (∑ i, ∑ j, (X i j).im^2) :=
  sums (f := fun t i j => (m t i j).im^2) (fun i j => (h i j).im.pow 2)

end
end Tidal.Optics
