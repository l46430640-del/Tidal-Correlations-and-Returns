import Tidal.Bounds.Match
import Tidal.Jets.Slice

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
open Jets
variable {A : α → ℝ} {ι : Type*} [Fintype ι]
  {f : ι → α → ℂ × (ι → ℂ) → ℂ} {d : α → ι → ℂ} {k : ι → ℕ}

def jetMap (f : ι → α → ℂ × (ι → ℂ) → ℂ) (k : ι → ℕ) (i : α) (p : ι → ℂ) (j : ι) :=
  (D (axis (ι → ℂ)))^[k j] (f j i) (0,p)

def RealFamily (s : Scale α) (u : α → ℂ × (ι → ℂ) → ℂ) :=
  ∀ᶠ z in (s.space (ℂ × (ι → ℂ))).l,
    z.2.1.im = 0 → Disk.IsReal z.2.2 → (u z.1 z.2).im = 0

theorem jetMap_real (hf : ∀ j, Tame s (f j)) (hr : ∀ j, RealFamily s (f j)) (k : ι → ℕ) :
    ∀ᶠ z in (s.space (ι → ℂ)).l, Disk.IsReal z.2 → Disk.IsReal (jetMap f k z.1 z.2) := by
  have H : ∀ᶠ z in (s.space (ι → ℂ)).l, ∀ j, Disk.IsReal z.2 →
      (jetMap f k z.1 z.2 j).im = 0 := by
    refine eventually_all.mpr fun j => ?_
    have h := line_over s (ι → ℂ)
    filter_upwards [h.tends.eventually (hf j).localFn,
      h.tends.eventually (Scale.uniform_near (hr j))] with z hz h' hp
    apply line_real_jets hz _ (k j)
    have ht : Tendsto (fun t : ℝ => ((t:ℂ),z.2)) (𝓝 0) (𝓝 ((0:ℂ),z.2)) := by
      simpa using ((Complex.continuous_ofReal.prodMk (continuous_const (y := z.2))).tendsto 0)
    exact (ht.eventually h').mono fun _ hm => hm rfl hp
  exact H.mono fun _ hz hp j => hz j hp

/-- Select one real parameter vector that matches every prescribed real
spatial derivative, including entries of order zero. -/
theorem exact_jets (h : Late s A) (hd : ∀ᶠ i in s.l, Disk.IsReal (d i))
    (hf : ∀ j, Tame s (f j)) (hr : ∀ j, RealFamily s (f j))
    (he : ∀ j, Rapid s A (fun i p => jetMap f k i p j - (d i j + p j))) :
    ∃ p : α → ι → ℂ, Tiny s A p ∧ ∀ᶠ i in s.l, Disk.IsReal (p i) ∧
      jetMap f k i (p i) = d i ∧
      ∀ j, iteratedDeriv (k j) (onLine (f j i) (p i)) 0 = (d i j).re := by
  obtain ⟨p,hp,h'⟩ := exact_parameters h hd (jetMap_real hf hr k) he
  have h₀ := (hp.over h).tends
  have hm : ∀ᶠ i in s.l, ∀ j, Local (0,p i) (f j i) := eventually_all.mpr
    fun j => h₀.eventually ((line_over s (ι → ℂ)).tends.eventually (hf j).localFn)
  refine ⟨p,hp,?_⟩
  filter_upwards [h',hm] with i hi hi'
  exact ⟨hi.1,hi.2,fun j => (line_zero (hi' j) (k j)).trans
    (congrArg Complex.re (congrFun hi.2 j))⟩

theorem Tame.real_bounds {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] {u : α → ℂ × P → ℂ} {p : α → P}
    (hu : Tame s u) (h : Late s A) (hp : Tiny s A p) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.l, ∀ x : ℝ, |x| ≤ Real.exp (-ε*A i) →
      ∀ j ≤ m, |iteratedDeriv j (onLine (u i) (p i)) x| ≤ Real.exp (ε*A i) := by
  have hd : ∀ᶠ i in s.l, ∀ j ≤ m, ∀ x : ℂ, ‖x‖ ≤ Real.exp (-ε*A i) →
      ‖(D (axis P))^[j] (u i) (x,p i)‖ ≤ Real.exp (ε*A i) :=
    (eventually_all_finite (finite_Iic m)).mpr fun j _ =>
      ((((hu.iterate (axis P) j).slice hp h).subexp h hε).mono fun _ hi x hx => (hi x hx).2)
  obtain ⟨k,hk⟩ := Scale.uniform.mp ((Bounds.slice hp h).tends.eventually hu.localFn)
  filter_upwards [hd,hk,h.lower (k-1) hε,s.enlarge k 2] with i hi h' h₁ h₂ x hx j hj
  have hx' : ‖(x:ℂ)‖ ≤ Real.exp (-ε*A i) := by simpa using hx
  have hm : Local ((x:ℂ),p i) (u i) := h' _ (by linarith [s.pos (k-1) i])
  rw [line_at hm]
  exact (Complex.abs_re_le_norm _).trans (hi _ hj _ hx')

end
end Tidal.Bounds
