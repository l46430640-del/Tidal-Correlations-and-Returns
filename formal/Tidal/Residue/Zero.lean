import Tidal.Residue.Image

open Set Filter Topology Real
namespace Tidal.Residue
noncomputable section
open scoped Classical

variable {ι : Type} {s : Scale ι} {f g : ι → ℝ} {x y : s.K}

theorem small_iff : Read s f 0 ↔ ∃ a > (0:ℝ), ∀ᶠ i in s.u, |f i| ≤ exp (-(a*s.height i)) := by
  constructor
  · intro h
    obtain ⟨a,ha,hb⟩ := Scale.reduce_zero.mp h.val
    rw [Germ.abs_def] at hb
    refine ⟨-a,neg_pos.mpr ha,?_⟩
    simp only [neg_mul,neg_neg]
    exact Germ.coe_le.mp hb
  rintro ⟨a,ha,he⟩
  have hh : s.Small f := by
    refine ⟨-a,neg_lt_zero.mpr ha,?_⟩
    rw [Germ.abs_def,Scale.grow]
    simp only [neg_mul]
    exact Germ.coe_le.mpr he
  exact ⟨hh.moderate,Scale.reduce_zero.mpr hh⟩

theorem small (hf : Read s f x) : x = 0 ↔ Read s f 0 :=
  ⟨fun h => h ▸ hf,fun h => hf.only h⟩

theorem reader (h : s.Moderate f) : ∃ x, Read s f x :=
  ⟨_,h,rfl⟩

theorem bounded (hg : Read s g y) (h : ∀ᶠ i in s.u, |f i| ≤ g i) : ∃ x, Read s f x := by
  refine reader fun a ha => le_trans ?_ (hg.mod _ ha)
  rw [Germ.abs_def]
  exact (show (Germ.map abs (f:s.G)) ≤ (g:s.G) from Germ.coe_le.mpr h).trans (le_abs_self _)

theorem squeezed (hg : Read s g 0) (h : ∀ᶠ i in s.u, |f i| ≤ g i) : Read s f 0 := by
  obtain ⟨x,hx⟩ := bounded hg h
  rwa [abs_nonpos_iff.mp (hx.abs.le hg h)] at hx

theorem Read.between (hf : Read s f x) (hg : Read s g y) {h : ι → ℝ}
    (hl : ∀ᶠ i in s.u, f i ≤ h i) (hu : ∀ᶠ i in s.u, h i ≤ g i) :
    ∃ z, Read s h z ∧ x ≤ z ∧ z ≤ y := by
  have hh : ∀ᶠ i in s.u, |h i| ≤ |f i|+|g i| := by
    filter_upwards [hl,hu] with i h1 h2
    rw [abs_le]
    constructor <;> linarith only [h1,h2,neg_le_abs (f i),le_abs_self (g i),
      abs_nonneg (f i),abs_nonneg (g i)]
  obtain ⟨z,hz⟩ := bounded (hf.abs.add hg.abs) hh
  exact ⟨z,hz,hf.le hz hl,hz.le hg hu⟩

theorem Read.same (hf : Read s f x) (hg : Read s g y) (he : Read s (fun i => f i-g i) 0) :
    x = y := sub_eq_zero.mp ((hf.sub hg).only he)

theorem Read.adjust {h : ι → ℝ} (hf : Read s f x) (hg : Read s g 0)
    (he : ∀ᶠ i in s.u, |h i-f i| ≤ g i) : Read s h x := by
  have hh := (squeezed hg he).add hf
  simp only [zero_add,sub_add_cancel] at hh
  exact hh

theorem Read.finite (hf : Read s f x) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ i in s.u, |f i| ≤ exp (a*s.height i) := by
  have he := hf.mod a ha
  rw [Germ.abs_def] at he
  exact Germ.coe_le.mp he

theorem Read.sq_zero (h : Read s (fun i => f i^2) 0) : Read s f 0 := by
  obtain ⟨a,ha,he⟩ := small_iff.mp h
  refine small_iff.mpr ⟨a/2,half_pos ha,?_⟩
  filter_upwards [he] with i hi
  rw [abs_of_nonneg (sq_nonneg _)] at hi
  rw [← sq_le_sq₀ (abs_nonneg _) (exp_pos _).le,sq_abs,sq (exp _),← exp_add]
  exact hi.trans_eq (by congr 1; ring)

theorem Read.of_square (h : Read s (fun i => f i^2) x) : ∃ z, Read s f z ∧ z^2 = x := by
  obtain ⟨z,hz⟩ := bounded (h.add (Read.one s)) (f := f) (.of_forall fun i => by
    nlinarith only [sq_abs (f i),sq_nonneg (|f i|-1),abs_nonneg (f i)])
  exact ⟨z,hz,(hz.pow 2).only h⟩

theorem Read.ratio (hf : Read s f x) (h : x ≠ 0) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ i in s.u, exp (-(a*s.height i)) < |f i| := by
  have he : Read s (fun i => exp (-(a*s.height i))) 0 := by
    exact small_iff.mpr ⟨a,ha,.of_forall fun _ => (abs_of_pos (exp_pos _)).le⟩
  exact he.lt hf.abs (abs_pos.mpr h)

end
end Tidal.Residue
