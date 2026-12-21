import Tidal.Collar.Patch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
open Takeoff Realize
variable {a r : α → Piece} {δ : ℝ}

open Landing Real
variable {m : ℕ} {A s p d n g σ θ t : α → ℝ} {ν δ₀ G κ c R q : ℝ}
  {V L J : Set ℝ} {o : Turn.Orbit}

def span (b : Window α) := Strip.clock b.s (fun i => {x | |x| ≤ b.w i})

theorem spread (b : Window α) : Over b.s (span b) Prod.fst := Strip.base_over _ _

theorem origin (b : Window α) : Tendsto Prod.snd (span b).l (𝓝 (0:ℝ)) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _
    ((b.s.shrinks one_pos).comp (spread b).tends)
  show ∀ᶠ i in b.s.l, ∀ x, |x| ≤ b.w i → ‖x‖ ≤ b.s.size (-1) i
  exact (b.tiny (-1)).mono fun _ hi _ hx => (Real.norm_eq_abs _).le.trans (hx.trans hi)

theorem spread_near {z : α → Point} {K : Set Point} (h : Near b.s z K) (ν : ℝ) :
    Near (span b) (fun u => shift ν (z u.1) u.2) K := by
  have hu : Near (span b) (fun u => z u.1) K := ⟨h.compact,h.tends.comp (spread b).tends⟩
  refine ⟨h.compact,tendsto_def.mpr fun U hU => ?_⟩
  apply (hu.prod (Near.point (origin b))).event
    (P := fun u => shift ν u.1 u.2 ∈ U)
  rintro ⟨y,x⟩ ⟨hy,hx⟩
  change x = 0 at hx
  subst x
  have hc : Continuous (fun u : Point × ℝ => shift ν u.1 u.2) := by unfold shift; fun_prop
  exact hc.continuousAt.eventually (by
    simp only [shift_zero]; exact nhds_le_nhdsSet hy hU)

def shifted (A g σ θ : α → ℝ) (ν : ℝ) (u : α × ℝ) :=
  point (A u.1) (g u.1) (σ u.1) (θ u.1+ν*u.2)

theorem full_slice (h : Departure b.s A d n g σ ν V m δ₀ G)
    (hl : IsCompact L) (hp : ∀ x ∈ L, sin x ≠ 0) (ht : ∀ᶠ i in b.s.l, θ i ∈ L) :
    Slice (span b) (A ∘ Prod.fst) (d ∘ Prod.fst) (n ∘ Prod.fst) ν
      (shifted A g σ θ ν) (zone V L) m δ₀ G := by
  have hs := h.slice hl hp ht
  have he := spread_near hs.toNear ν
  simp only [shift,point,← angle_add] at he
  have hu := transfer h (spread b)
  exact ⟨⟨he,hs.position⟩,hu.positive,hu.even,hu.frequency,hu.margin,hu.small,hu.late,
    hu.size,hu.twist,hu.density,hu.lower,hu.leg.mono fun _ hi => ⟨hi.1,hi.2.1⟩⟩

theorem center_shift (s p n θ x ν : ℝ) (j : Field) (l : ℕ) :
    iteratedDeriv l (circle ν s p n θ j) x =
    iteratedDeriv l (circle ν s p n (θ+ν*x) j) 0 := by
  have he : circle ν s p n (θ+ν*x) j = fun y => circle ν s p n θ j (y+x) := by
    funext y
    cases j <;> simp only [circle,show θ+ν*x+ν*y = θ+ν*(y+x) by ring]
  simp only [he,iteratedDeriv_comp_add_const,zero_add]

theorem ordinary_of_bounds (hf : On b (fun i x => ContDiffAt ℝ ∞ (f i) x))
    (he : ∀ j ≤ k, Bounds.Bounded (span b) (fun u => iteratedDeriv j (f u.1) u.2)) :
    Ordinary b k f := by
  obtain ⟨p,hp⟩ := Bounds.Bounded.vector (d := fun u : α × ℝ =>
    fun j : Fin (k+1) => iteratedDeriv j.val (f u.1) u.2)
    (s := span b) (fun j => he j (Nat.le_of_lt_succ j.isLt))
  exact ⟨_,power_bound b.s p,(hf.and (Strip.during.mp hp)).mono fun i hi x hx =>
    ⟨hi.1 x hx,fun j hj => by
      rw [one,← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (k+1))).trans (hi.2 x hx)⟩⟩

end
end Tidal.Collar
