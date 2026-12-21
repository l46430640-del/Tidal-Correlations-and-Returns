import Tidal.Mosaic.Sum

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mosaic
noncomputable section
open scoped NNReal

open Real Collar Quadrature Reduced
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {i j : ι}
  {P r x y A B E C s t u κ c θ : ℝ} {d e : Piece} {f : ι → Piece}
  {G g : World} {w : ι → World} {o : Turn.Orbit} {k : ℕ} {R V : ℝ → ℝ}

def band (a b : ι → ℝ) (r : ℝ) (i : ι) := Icc (a i-4*r) (b i+4*r)
def neighborhood (a b : ι → ℝ) (P r : ℝ) (i : ι) (x : ℝ) :=
  ∃ l : ℤ, x-l*P ∈ band a b r i

structure Room (P r : ℝ) (a b : ι → ℝ) : Prop where
  period : 0 < P
  margin : 0 ≤ r
  width : ∀ i, a i < b i
  fit : ∀ i, band a b r i ⊆ Ioo 0 P
  apart : Pairwise (Function.onFun Disjoint (band a b r))

def Supports (P r : ℝ) (a b : ι → ℝ) (d : Piece) (f : ι → Piece) :=
  ∀ i, Tiling.confined (a i-r) (b i+r) P (f i) d

omit [Fintype ι] in
theorem near (hx : x ∈ Icc (a i) (b i)) (hy : |y-x| ≤ 4*r) :
    neighborhood a b P r i y := by
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  exact ⟨0,by norm_num [band]; constructor <;> linarith [hx.1,hx.2]⟩

namespace Room
variable (h : Room P r a b)
include h

omit [Fintype ι] in
theorem same (hi : neighborhood a b P r i x) (hj : neighborhood a b P r j x) :
    i = j := by
  obtain ⟨l,hl⟩ := hi
  obtain ⟨m,hm⟩ := hj
  have hu := existsUnique_sub_zsmul_mem_Ico h.period x 0
  rw [zero_add] at hu
  have he : l = m := hu.unique (by rw [zsmul_eq_mul]; exact Ioo_subset_Ico_self (h.fit i hl))
    (by rw [zsmul_eq_mul]; exact Ioo_subset_Ico_self (h.fit j hm))
  subst m
  by_contra hn
  exact Set.disjoint_left.mp (h.apart hn) hl hm

omit [Fintype ι] in
theorem free (i : ι) : ¬neighborhood a b P r i 0 := by
  rintro ⟨l,hl⟩
  exact Moor.outside (a := 0) (b := P) h.period (by simp) l (h.fit i hl)

omit [Fintype ι] in
theorem quiet (hf : Supports P r a b d f) (hi : ¬neighborhood a b P r i x) :
    (f i).Germ d x := by
  apply hf
  intro l hl
  exact hi ⟨l,⟨by linarith only [h.margin,hl.1],by linarith only [h.margin,hl.2]⟩⟩

theorem initial (hf : Supports P r a b d f) : (assemble d f).Germ d 0 :=
  outside fun i => h.quiet hf (h.free i)

theorem local_eq (hf : Supports P r a b d f) (hi : neighborhood a b P r i x) :
    (assemble d f).Germ (f i) x :=
  interior fun _ hn => h.quiet hf (fun hh => hn (h.same hh hi))

theorem cases_at (hf : Supports P r a b d f) (x : ℝ) :
    (assemble d f).Germ d x ∨ ∃ i, (assemble d f).Germ (f i) x := by
  by_cases he : ∃ i, neighborhood a b P r i x
  · exact Or.inr ⟨_,h.local_eq hf he.choose_spec⟩
  exact Or.inl (outside fun i => h.quiet hf (not_exists.mp he i))

end Room

end
end Tidal.Mosaic
