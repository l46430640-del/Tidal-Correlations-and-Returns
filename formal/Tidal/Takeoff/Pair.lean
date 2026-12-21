import Tidal.Takeoff.Face

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff ENat
variable {ν r g θ σ : ℝ} {f : Point → ℝ} {z : Point} {k m : ℕ}

structure Pair (ν g σ : ℝ) (k : ℕ) : Prop where
  sign : σ^2 = 1
  left : ∀ θ, sin θ ≠ 0 → family ν k (0,g,θ) = -ν/(1-σ*cos θ)
  right : ∀ θ, sin θ ≠ 0 → family ν (k+1) (0,g,θ) = -σ*(g-k)*sin θ

theorem initial (ν g : ℝ) : Pair ν g 1 0 := by
  refine ⟨by norm_num,fun θ ht => ?_,fun θ _ => ?_⟩
  · have hc : 1 - cos θ ≠ 0 := by simpa [cap,back] using at_face ht g
    simp [family,first,skew,cap,back,div_self hc]
  · simp [family,second]

theorem phase_deriv (θ ν : ℝ) :
    HasDerivAt (fun x => θ + ν*x) ν 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul ν).const_add θ)

theorem sin_near (ν : ℝ) (ht : sin θ ≠ 0) :
    ∀ᶠ x in 𝓝 (0:ℝ), sin (θ+ν*x) ≠ 0 :=
  (phase_deriv θ ν).sin.continuousAt.eventually_ne (by simpa)

theorem Pair.step (h : Pair ν g σ k) (hv : ν ≠ 0) (hg : (k:ℝ) < g) :
    Pair ν g (-σ) (k+2) := by
  have hs := h.sign
  have hσ : σ ≠ 0 := by intro he; simp [he] at hs
  have hkg := sub_ne_zero.mpr hg.ne'
  have hl : ∀ θ, sin θ ≠ 0 → family ν (k+2) (0,g,θ) = -ν/(1- -σ*cos θ) := by
    intro θ ht
    rw [family,Pi.add_apply,h.left θ ht]
    have he : row ν (0,g,θ) (fun z => 2 * (speed z - k) / family ν (k+1) z)
        =ᶠ[𝓝 (0:ℝ)] fun x => -2*σ/sin (θ+ν*x) := by
      filter_upwards [sin_near ν ht] with x hx
      change 2 * (speed (0,g,θ+ν*x) - k) / family ν (k+1) (0,g,θ+ν*x) = _
      rw [speed_zero hx,h.right _ hx]
      field_simp
      nlinarith
    have hd := ((hasDerivAt_const (0:ℝ) (-2*σ)).fun_div (phase_deriv θ ν).sin (by simpa)).deriv
    simp only [mul_zero,add_zero] at hd
    unfold tangent
    rw [he.deriv_eq,hd,neg_mul σ,sub_neg_eq_add]
    obtain ⟨hc,hd⟩ := product_cap ht hs
    have hc' : sin θ ^ 2 = (1-σ*cos θ)*(1+σ*cos θ) := by
      linear_combination sin_sq_add_cos_sq θ + cos θ ^ 2 * hs
    rw [hc']
    field_simp
    ring
  refine ⟨by rw [neg_sq,hs],hl,?_⟩
  intro θ ht
  rw [show k+2+1 = k+1+2 by omega, family.eq_3,Pi.add_apply,h.right θ ht]
  have he : row ν (0,g,θ) (fun z => 2 * (speed z - ((k+1:ℕ):ℝ)) / family ν (k+2) z)
      =ᶠ[𝓝 (0:ℝ)] fun x => (-2*(g-((k+1:ℕ):ℝ))/ν) * (1+σ*cos (θ+ν*x)) := by
    filter_upwards [sin_near ν ht] with x hx
    change 2*(speed (0,g,θ+ν*x) - _) / family ν (k+2) (0,g,θ+ν*x) = _
    rw [speed_zero hx,hl _ hx,neg_mul σ,sub_neg_eq_add,div_div_eq_mul_div]
    ring
  have hd := ((((phase_deriv θ ν).cos.const_mul σ).const_add 1).const_mul
    (-2*(g-((k+1:ℕ):ℝ))/ν)).deriv
  simp only [mul_zero,add_zero] at hd
  unfold tangent
  rw [he.deriv_eq,hd]
  push_cast
  field_simp
  ring

theorem pairs (hv : ν ≠ 0) (hk : Even k) (hg : (k:ℝ) < g) :
    ∃ σ, Pair ν g σ k := by
  obtain ⟨k,rfl⟩ := hk
  induction k with
  | zero => exact ⟨_,initial _ _⟩
  | succ k ih =>
    rw [show k+1+(k+1) = k+k+2 by omega] at hg ⊢
    have h : ((k+k:ℕ):ℝ) < g := lt_trans (by norm_cast; omega) hg
    obtain ⟨_,hp⟩ := ih h
    exact ⟨_,hp.step hv h⟩

theorem face_ne (hv : ν ≠ 0) (ht : sin θ ≠ 0) (hg : (k:ℝ) < g) :
    family ν k (0,g,θ) ≠ 0 := by
  rcases Nat.even_or_odd k with he | ⟨l,hl⟩
  · obtain ⟨_,h⟩ := pairs hv he hg
    rw [h.left θ ht]
    exact div_ne_zero (neg_ne_zero.mpr hv) (product_cap ht h.sign).1
  · rw [hl] at hg ⊢
    have hx : ((2*l:ℕ):ℝ) < g := lt_trans (by norm_cast; omega) hg
    obtain ⟨σ,h⟩ := pairs hv (even_two_mul l) hx
    have hσ : σ ≠ 0 := by have := h.sign; intro he; simp [he] at this
    rw [h.right θ ht]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσ) (sub_ne_zero.mpr hx.ne')) ht

end
end Tidal.Takeoff
