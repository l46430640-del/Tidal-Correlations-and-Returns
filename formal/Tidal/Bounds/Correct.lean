import Tidal.Bounds.Rapid
import Mathlib.Topology.MetricSpace.Contracting

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {R : Set X} {r : ℝ}

/-- The radius only needs to dominate the residual at zero. The invariant
closed set can be the real slice of the space of complex variations. -/
theorem correct_ball {f : X → X} (hR : IsClosed R) (h₀ : (0:X) ∈ R) (hr : 0 < r)
    (hs : ‖f 0‖ ≤ r/2)
    (hf : ∀ x ∈ closedBall (0:X) r, DifferentiableAt ℂ f x ∧
      ‖fderiv ℂ f x‖ ≤ 1/2 ∧ (x ∈ R → f x ∈ R)) :
    ∃ x ∈ R, f x = x ∧ ‖x‖ ≤ 2*‖f 0‖ ∧
      ∀ y ∈ closedBall (0:X) r, f y = y → y = x := by
  have hL {x y : X} (hx : x ∈ closedBall (0:X) r) (hy : y ∈ closedBall (0:X) r) :
      ‖f x - f y‖ ≤ 1/2 * ‖x-y‖ :=
    (convex_closedBall (0:X) r).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ) (fun _ h => (hf _ h).1) (fun _ h => (hf _ h).2.1) hy hx
  have h0 := mem_closedBall_self (x := (0:X)) hr.le
  have hbound {x : X} (hx : x ∈ closedBall (0:X) r) : ‖f x‖ ≤ ‖f 0‖ + ‖x‖/2 := by
    have h := hL hx h0
    rw [sub_zero] at h
    linarith [norm_sub_norm_le (f x) (f 0)]
  let S := closedBall (0:X) r ∩ R
  have hmaps : MapsTo f S S := by
    intro x hx
    refine ⟨?_, (hf _ hx.1).2.2 hx.2⟩
    have h := hbound hx.1
    have hx' := hx.1
    rw [mem_closedBall,dist_zero_right] at hx' ⊢
    linarith
  let F : S → S := fun x => ⟨f x,hmaps x.2⟩
  have hc : ContractingWith (1/2) F := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (f x) (f y) ≤ _ * dist (x:X) (y:X)
    rw [dist_eq_norm,dist_eq_norm]
    simpa using hL x.2.1 y.2.1
  let : Nonempty S := ⟨⟨0,h0,h₀⟩⟩
  let : IsClosed S := isClosed_closedBall.inter hR
  let x := hc.fixedPoint F
  have hx : f x = x := congrArg Subtype.val hc.fixedPoint_isFixedPt
  refine ⟨x,x.2.2,hx,?_,?_⟩
  · have h := hbound x.2.1
    rw [hx] at h
    linarith
  · intro y hy he
    have h := hL hy x.2.1
    rw [he,hx] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y - (x:X))]))

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
variable {A : α → ℝ}

theorem select_eventually {Y : Type*} [Nonempty Y] {l : Filter α} {q : α → Y → Prop}
    (h : ∀ᶠ i in l, ∃ y, q i y) : ∃ y : α → Y, ∀ᶠ i in l, q i (y i) := by
  classical
  refine ⟨fun i => if hi : ∃ y, q i y then hi.choose else Classical.arbitrary Y,?_⟩
  filter_upwards [h] with i hi
  rw [dif_pos hi]
  exact hi.choose_spec

/-- Invert a perturbation of the identity. The correcting parameter is
exponentially small, and is unique even among complex corrections in
a disk of inverse-power radius. -/
theorem Rapid.correct {u : α → X → X} (hu : Rapid s A u) (h : Late s A)
    (hR : IsClosed R) (h₀ : (0:X) ∈ R)
    (hr : ∀ᶠ z in (s.space X).l, z.2 ∈ R → u z.1 z.2 ∈ R) :
    ∃ p : α → X, Tiny s A p ∧ ∃ a : ℝ, ∀ᶠ i in s.l,
      p i ∈ R ∧ u i (p i) = p i ∧ ‖p i‖ ≤ 2*‖u i 0‖ ∧
        ∀ y ∈ closedBall (0:X) (s.size a i), u i y = y → y = p i := by
  have hg : ∀ᶠ z in (s.space X).l, ‖fderiv ℂ (u z.1) z.2‖ ≤ 1/2 :=
    ((hu.gradient h).tends (h.space X)).norm.eventually
      (ge_mem_nhds (by rw [norm_zero]; norm_num))
  obtain ⟨a,ha⟩ := Scale.uniform.mp (hu.diff.and (hg.and hr))
  have hm : ∀ᶠ i in s.l, ∃ x ∈ R, u i x = x ∧ ‖x‖ ≤ 2*‖u i 0‖ ∧
      ∀ y ∈ closedBall (0:X) (s.size (a-1) i), u i y = y → y = x := by
    filter_upwards [ha,s.enlarge a 2,s.enlarge (a-1) 2,hu.central.small h (a-1-1)]
      with i hi he he' h'
    refine correct_ball hR h₀ (s.pos _ _) (by linarith) fun x hx => hi x ?_
    rw [mem_closedBall,dist_zero_right] at hx
    linarith [s.pos (a-1) i]
  obtain ⟨p,hp⟩ := select_eventually hm
  refine ⟨p,hu.central.product h (Bounded.const _ (2:ℝ)) ?_,a-1,hp⟩
  filter_upwards [hp] with i hi
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_comm]
  exact hi.2.2.1

end
end Tidal.Bounds
