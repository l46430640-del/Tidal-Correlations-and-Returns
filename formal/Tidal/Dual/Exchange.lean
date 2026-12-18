import Tidal.Dual.Tangent

open Set Filter Topology Real
namespace Tidal.Dual
noncomputable section
open Tidal.Frame Turn
open scoped Classical

/-! In the time parameter dT = n dt the duality has no lapse
factors: χ' = Y² Q_x and R² χ_x = Y² Q'. -/

variable {o : Orbit} {t : ℝ}

theorem orbit_metric (o : Orbit) (t x : ℝ) :
    U o t x ^ 2 = Y (o.s t) x ∧ V o t x ^ 2 = o.R t ^ 2 / Y (o.s t) x := by
  simp [U,V,Y,mul_pow,root_sq]

theorem along (ht : o.a ≤ t) (x : ℝ) :
    HasDerivAt (fun u => χ (o.s u) x)
      (Y (o.s t) x ^ 2*o.p t*sin x) t := by
  convert! potential (o.flow t ht).hs (hasDerivAt_const t x) using 1
  simp only [horiz,Y,spin]
  ring

theorem across (s x : ℝ) :
    HasDerivAt (χ s) (-(Y s x*tilt s x*sinh s)) x := by
  convert! potential (hasDerivAt_const x s) (hasDerivAt_id' x) using 1
  unfold horiz
  ring

theorem shear_deriv (o : Orbit) (c t x : ℝ) :
    HasDerivAt (shear o c t) (o.p t*sin x) x := by
  convert! ((hasDerivAt_cos x).const_mul (o.p t)).const_sub (c+2*(o.h t-o.h o.a)) using 1
  ring

def Exchange (o : Orbit) (Q : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ≥ o.a, ∀ x,
    HasDerivAt (Q t) (deriv (fun u => χ (o.s u) x) t / Y (o.s t) x ^ 2) x ∧
    HasDerivAt (fun u => Q u x)
      (o.R t ^ 2 * deriv (χ (o.s t)) x / Y (o.s t) x ^ 2) t

theorem reconstruct (o : Orbit) (c : ℝ) : Exchange o (shear o c) := by
  intro t ht x
  rw [(along ht x).deriv,(across ..).deriv]
  have := pos (o.s t) x
  constructor
  · apply (shear_deriv ..).congr_deriv
    field_simp
  have h := (((o.dh ht).sub_const (o.h o.a)).const_mul 2 |>.const_add c).sub
    ((o.flow t ht).hp.mul_const (cos x))
  convert! h using 1
  have := cone_pos (o.s t) x
  unfold Y tilt Orbit.j
  field_simp
  ring

private theorem constant {g f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ uIcc a b, ∃ d, HasDerivAt g d x ∧ HasDerivAt f d x) :
    g b-f b = g a-f a := by
  have hd (x) (hx : x ∈ uIcc a b) : HasDerivAt (fun t => g t-f t) 0 x := by
    obtain ⟨d,hg,hf⟩ := h x hx
    exact (hg.sub hf).congr_deriv (sub_self d)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0) hd
    intervalIntegrable_const
  simpa [sub_eq_zero] using he.symm

theorem unique {Q : ℝ → ℝ → ℝ} (h : Exchange o Q) :
    ∃! c : ℝ, ∀ t ≥ o.a, ∀ x, Q t x = shear o c t x := by
  let c := Q o.a 0 + o.p o.a
  refine ⟨c,?_,?_⟩
  · intro t ht x
    have ha : Q o.a 0 = shear o c o.a 0 := by simp [shear,c]
    have hx : Q t x-shear o c t x = Q t 0-shear o c t 0 :=
      constant fun u _ => ⟨_,(h _ ht u).1,(reconstruct o c _ ht u).1⟩
    have ht' : Q t 0-shear o c t 0 = Q o.a 0-shear o c o.a 0 := by
      apply constant (g := fun u => Q u 0) (f := fun u => shear o c u 0)
      intro u hu
      rw [uIcc_of_le ht] at hu
      exact ⟨_,(h _ hu.1 0).2,(reconstruct o c _ hu.1 0).2⟩
    exact sub_eq_zero.mp (hx.trans (ht'.trans (sub_eq_zero.mpr ha)))
  intro b hb
  simp [c,hb o.a le_rfl 0,shear]

theorem origin (hs : o.s t = 0) (c : ℝ) :
    (∀ x, Y (o.s t) x = 1 ∧ χ (o.s t) x = 0 ∧
      |deriv (shear o c t) x| ≤ |o.p t|) ∧
    deriv (shear o c t) (π/2) = o.p t := by
  simp only [hs,(shear_deriv o c t _).deriv,sin_pi_div_two,mul_one,and_true]
  intro x
  simp [Y,cone,χ,abs_mul,mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)]

theorem Exchange.of_agree {f Q : ℝ → ℝ → ℝ} (h : Exchange o f)
    (he : ∀ t ≥ o.a, ∀ x, Q t x = f t x)
    (hd : ∀ t ≥ o.a, ∀ x, DifferentiableAt ℝ (fun u => Q u x) t) : Exchange o Q := by
  intro t ht x
  obtain ⟨hx,ht'⟩ := h t ht x
  refine ⟨hx.congr_of_eventuallyEq (Eventually.of_forall (he _ ht)),?_⟩
  have hv := (hd t ht x).hasDerivAt
  have hu := uniqueDiffWithinAt_Ici t
  apply hv.congr_deriv
  rw [← hv.hasDerivWithinAt.derivWithin hu]
  exact (ht'.hasDerivWithinAt.congr (fun u hu => he u (ht.trans hu) x) (he t ht x)).derivWithin hu

end
end Tidal.Dual
