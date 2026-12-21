import Tidal.Reduced.Escort

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mosaic
noncomputable section
open scoped NNReal

open Real Collar Quadrature Reduced
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {i j : ι}
  {P r x y A B E C s t u κ c θ : ℝ} {d e : Piece} {f : ι → Piece}
  {G g : World} {w : ι → World} {o : Turn.Orbit} {k : ℕ} {R V : ℝ → ℝ}

/-- The sum is evaluated before any evolution. Interior equality
with a single summand ensures the nonlinear constraints. -/
def assemble (d : Piece) (f : ι → Piece) : Piece where
  p j x := d.p j x + ∑ i, ((f i).p j x - d.p j x)
  d x := d.d x + ∑ i, ((f i).d x - d.d x)
  q x := d.q x + ∑ i, ((f i).q x - d.q x)

theorem commutes (d : Piece) (f : ι → Piece) (P : ℝ) :
    (assemble d f).move P = assemble (d.move P) (fun i => (f i).move P) := rfl

theorem periodic (hd : d.move P = d) (hf : ∀ i, (f i).move P = f i) :
    (assemble d f).move P = assemble d f := by rw [commutes,hd,funext hf]

theorem outside (h : ∀ i, (f i).Germ d x) :
    (assemble d f).Germ d x := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ i, (f i).Same d y := eventually_all.mpr h
  filter_upwards [hh] with y hy
  exact ⟨fun k => by simp [assemble,fun i => (hy i).1 k],
    by simp [assemble,fun i => (hy i).2.1],by simp [assemble,fun i => (hy i).2.2]⟩

theorem only_one {F : ι → ℝ} {z : ℝ} (h : ∀ j, j ≠ i → F j = z) :
    z + ∑ j, (F j - z) = F i := by
  rw [Finset.sum_eq_single i (fun j _ hj => sub_eq_zero.mpr (h j hj))
      (by simp),add_sub_cancel]

theorem interior (h : ∀ j, j ≠ i → (f j).Germ d x) :
    (assemble d f).Germ (f i) x := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → (f j).Same d y := by
    refine eventually_all.mpr (fun j => ?_)
    by_cases he : j = i
    · exact .of_forall (fun _ hn => (hn he).elim)
    exact (h j he).mono fun _ hy _ => hy
  filter_upwards [hh] with y hy
  exact ⟨fun k => only_one (F := fun j => (f j).p k y) (fun j hj => (hy j hj).1 k),
    only_one (F := fun j => (f j).d y) (fun j hj => (hy j hj).2.1),
    only_one (F := fun j => (f j).q y) (fun j hj => (hy j hj).2.2)⟩

end
end Tidal.Mosaic
