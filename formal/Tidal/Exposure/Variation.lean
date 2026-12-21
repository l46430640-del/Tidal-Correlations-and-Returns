import Tidal.Landing.Chosen
import Tidal.Frame.Coframe

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Exposure
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse Landing
variable {o : Orbit} {a : Train} {s t u v A C r κ : ℝ} {i : ℕ}
  {j : ℕ → ℕ} {x y : ℕ → ℝ}

def variation (o : Orbit) := Tidal.Frame.primitive o.a (fun t => |o.p t|)

theorem dvariation (ht : o.a ≤ t) : HasDerivAt (variation o) |o.p t| t :=
  Tidal.Frame.primitive_deriv
    (fun _ h => (o.flow _ h).hp.continuousAt.abs.continuousWithinAt) ht

theorem rises (hs : o.a ≤ s) (ht : s ≤ t) : variation o s ≤ variation o t :=
  increasing (f := variation o) (a := s) (b := t)
    (fun _ h => ⟨_,dvariation (hs.trans h.1),abs_nonneg _⟩)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

theorem early (ht : o.a ≤ t) :
    2 * (variation o t - variation o o.a) ≤
      4*(o.T t - o.T o.a) + log (o.φ o.a) - log (o.φ t) := by
  have he := deriv_compare (f := fun x => 2*variation o x)
    (g := fun x => 4*o.T x - Flux.logTwist o x) ht fun x hx =>
      ⟨_,_,(dvariation hx.1).const_mul _,
        ((o.dT hx.1).const_mul _).sub (Flux.dlogTwist hx.1),by linarith [o.p_lt hx.1]⟩
  unfold Flux.logTwist at he
  linarith

theorem sweep (hs : s ∈ arc a i) (ht : t ∈ arc a i) (hu : s ≤ t) (hv : t ≤ v) :
    variation a.o t - variation a.o s ≤ 2*a.o.age v := by
  have he := deriv_compare (f := variation a.o) (g := fun z => dir a i*a.o.s z) hu
    (fun z hz => by
      have hh : z ∈ arc a i := ⟨hs.1.trans hz.1,hz.2.trans ht.2⟩
      have hp := speed hh
      have hx : |a.o.p z| ≤ dir a i*a.o.p z := by
        rw [← abs_of_nonneg hp,abs_mul]
        rcases (orientation a i).1 with h|h <;> simp [h]
      exact ⟨_,_,dvariation (active hh),((a.o.flow _ (active hh)).hs.const_mul _),hx⟩)
  have hb z (hz : a.o.a ≤ z) (hy : z ≤ v) : |a.o.s z| ≤ a.o.age v := by
    have hh := a.o.age_le hz
    unfold Orbit.age at *
    linarith [a.o.T_le hz hy]
  apply he.trans
  have h₁ := abs_le.mp (hb s (active hs) (hu.trans hv))
  have h₂ := abs_le.mp (hb t (active ht) hv)
  rcases (orientation a i).1 with h|h <;> rw [h] <;> linarith

theorem late (h : OnLeg a κ (i+1) t) :
    variation a.o t - variation a.o (a.z i) ≤ 6*a.o.age t := by
  have hu (j) : crest a j ∈ arc a j := ⟨(contains a j).1.trans (top a j).1.1.le,le_rfl⟩
  have hv (j) : crest a j ∈ arc a (j+1) := by
    rw [arc,begin_succ]; exact ⟨le_rfl,(top a j).1.2.le.trans (top a (j+1)).1.1.le⟩
  have ht : t ∈ arc a (i+1+1) := by
    rw [arc,begin_succ]; exact ⟨h.after,h.before.trans (top _ _).1.1.le⟩
  have hi := (top a i).1.2.le.trans (top a (i+1)).1.1.le
  linarith only [sweep (contains a i) (hu i) (top a i).1.1.le (hi.trans h.after),
    sweep (hv i) (hu (i+1)) hi h.after,sweep (hv (i+1)) ht h.after le_rfl]

theorem selected (h : Series a (fun l => j l+1) C r) (hp : ∀ l, 1/2 < a.r (j l))
    (ht : ∀ᶠ l in atTop, OnLeg a κ (j l+1) (y l)) :
    ∀ᶠ l in atTop, 2*a.o.n (y l) ≤ a.o.n (a.z (j l)) := by
  filter_upwards [(h.density ht).eventually_lt_const h.short] with l hl
  have h₁ := energy_le (a.starts (j l)) (a.chain (j l)).ordered.le
  rw [energy_zero,energy_zero] at h₁
  have h₂ : a.v (j l+1) ≤ a.v (j l) :=
    le_of_sq_le_sq h₁ (a.vpos _).le
  rw [div_lt_iff₀ (a.vpos _)] at hl
  linarith only [hl,h₂,root a (j l),mul_lt_mul_of_pos_left (hp l) (a.vpos (j l))]

/-- A fall by half forces the twist to be visible somewhere on the
interval. Use the density squared to work directly in lambda time. -/
theorem trigger (hs : o.a ≤ s) (ht : s ≤ t) (ha : 0 ≤ o.T s)
    (hb : 0 < o.T t) (hn : 2*o.n t ≤ o.n s) :
    ∃ u ∈ Icc s t, o.n t ^ 2 / o.T t ≤ o.φ u := by
  by_contra! he
  let k := o.n t ^ 2 / o.T t
  have hm := deriv_compare (f := fun x => -(o.n x ^ 2)) (g := fun x => k * o.T x) ht
    (fun x hx => by
      have hu := hs.trans hx.1
      exact ⟨_,_,((o.flow _ hu).hn.pow 2).neg,(o.dT hu).const_mul _,
        by simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
           linarith only [mul_lt_mul_of_pos_right (show o.φ x < k from he x hx) (o.npos hu)]⟩)
  have hv : k * o.T t = o.n t^2 := div_mul_cancel₀ _ hb.ne'
  have hk : 0 < k := div_pos (pow_pos (o.npos (hs.trans ht)) _) hb
  have hq := pow_le_pow_left₀ (mul_nonneg two_pos.le (o.npos (hs.trans ht)).le) hn 2
  linarith only [hm,hv,hq,mul_nonneg hk.le ha,sq_pos_of_pos (o.npos (hs.trans ht))]

end
end Tidal.Exposure
