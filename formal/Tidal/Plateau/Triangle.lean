import Tidal.Plateau.Scalar

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ} {s : Scale ℕ}

namespace Tilt
open Optics Guard

section
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {u v w : Z R}

/-- The squared modulus of the quadratic coefficient in terms of the
three radii. At fixed extremes the largest value occurs at a tie. -/
theorem triangle (x y : Z R) :
    ns (Pencil.pair x y) = (ns y-ns x)^2 -
      (ns y-ns (-(x+y)))*(ns (-(x+y))-ns x) := by
  simp [Pencil.pair,ns_eq,sq]
  ring

theorem control (hu : u = -(v+w)) (hv : 0 < ns v)
    (h₁ : ns v ≤ ns u) (h₂ : ns u ≤ ns w) (hw : ns w < 4*ns v) :
    ns (Pencil.pair v w) < (3*ns v)^2 ∧
    16*ns (Pencil.pair v w)^3 < 27^2*ns (Pencil.prod v w)^2 := by
  have h := h₁.trans h₂
  have hh : ns (Pencil.pair v w) ≤ (ns w-ns v)^2 := by
    rw [triangle,← hu]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁))
  refine ⟨hh.trans_lt (pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr h) (by decide)),?_⟩
  have ht : 4*(ns w-ns v)^3 < 27*ns (Pencil.prod v w) := by
    have hw' := hv.trans_le h
    rw [Pencil.prod,← hu,map_mul,map_mul]
    linarith only [mul_pos (sub_pos.mpr hw) (sq_pos_of_pos
      (by positivity : 0 < 2*ns w+ns v)),mul_le_mul_of_nonneg_right h₁ (mul_pos hv hw').le]
  have h₀ : 0 ≤ ns (Pencil.pair v w) := by rw [ns_eq]; positivity
  have hf := pow_le_pow_left₀ h₀ hh 3
  linarith only [hf,pow_lt_pow_left₀ ht (by have := sub_nonneg.mpr h; positivity) (by decide : 2 ≠ 0)]

end

variable {f : ℕ → ℝ} {X : Core s.K} {n h z : s.K}

theorem angles (r : b.Zoom s) (hf : ∀ i, f i ∈ b.band i)
    (p : View s (fun _ => b.a) b.j X f (b.θ ∘ f) h z)
    (M : Sample s (here b f) n X.H 0 X.P h z) :
    let u := leading X.H X.P h z X.α X.β
    let v := side X.H X.P h z X.β
    let w := side X.H X.P h z X.α
    0 < ns v ∧ ns v ≤ ns u ∧ ns u ≤ ns w ∧ ns w < 4*ns v := by
  have ht : X.q < 2 := p.decision.mpr (((Read.one s).half.le p.r
    (.of_forall fun i => (b.chain.right i).le)).lt_of_ne p.branch.symm)
  have hv := mul_pos (Tidal.Precision.common_pos p.sweep p.unit) p.sweep.positive
  have e := r.visit_at hf
  have hz := p.from_zone (.of_forall fun i => b.in_zone (hf i))
  obtain ⟨u,v,w,l⟩ := Sharp.approximate e.epoch p.toAnchor e.window M hz
  have hs := Sensor.sorted p hz M (.of_forall fun i => Sensor.sign (hf i)) l
  dsimp only
  refine ⟨by rw [Tidal.Precision.leg p.sweep p.unit (.inr rfl)]; exact hv,
    l.low.left.normSq.le l.mid.left.normSq ?_,l.mid.left.normSq.le l.high.left.normSq ?_,?_⟩
  · filter_upwards [hs] with i hi
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hi.lower 2
  · filter_upwards [hs] with i hi
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hi.upper 2
  have he : X.α = X.q^2 * X.β := (div_eq_iff p.sweep.positive.ne').mp p.sweep.ratio
  rw [Tidal.Precision.leg p.sweep p.unit (.inl rfl),Tidal.Precision.leg p.sweep p.unit (.inr rfl),
    he,mul_left_comm]
  refine mul_lt_mul_of_pos_right ?_ hv
  have hl := pow_lt_pow_left₀ ht (zero_le_one.trans p.sweep.ordered.le) (by decide : 2 ≠ 0)
  norm_num at hl
  exact hl

theorem fit (r : b.Zoom s) (hf : ∀ i, f i ∈ b.band i)
    (p : View s (fun _ => b.a) b.j X f (b.θ ∘ f) h z)
    (M : Sample s (here b f) n X.H 0 X.P h z) :
    ∃ u v w, Fits u v w ∧ MRead s (fun i => Tides.A (here b f i)) (diag u v w) := by
  obtain ⟨hu,h₁,h₂,hw⟩ := angles r hf p M
  have hz := p.from_zone (.of_forall fun i => b.in_zone (hf i))
  obtain ⟨hs,hn,hh⟩ := positions M p.sweep hz
    (c := X.α) (d := X.β) (.inl ⟨rfl,rfl⟩)
  have ht := (control rfl hu h₁ h₂ hw).1
  have h' := fit_pair hs rfl hu h₁ le_rfl (h₁.trans h₂) ht
  rcases hn with hn|hn
  · exact ⟨_,_,_,h'.1,axes M p.sweep hn hh⟩
  exact ⟨_,_,_,h'.2,axes M p.sweep hn ((add_comm ..).trans hh)⟩

theorem signal_size (r : b.Zoom s) (hf : ∀ i, f i ∈ b.band i)
    (p : View s (fun _ => b.a) b.j X f (b.θ ∘ f) h z)
    (M : Sample s (here b f) n X.H 0 X.P h z) :
    ∀ᶠ i in s.u, 1 < ‖S (body b.a b.θ (f i))‖ ∧
      ‖S (body b.a b.θ (f i))‖ ≤ exp (s.height i) := by
  obtain ⟨hi,hj,hI,_⟩ := read_coeff p M
  obtain ⟨u,hu,hu',he⟩ := hi.norm
  obtain ⟨v,hv,_,he'⟩ := hj.norm
  obtain ⟨hl,h₁,h₂,hw⟩ := angles r hf p M
  have hu₀ : 0 < u := hu'.lt_of_ne fun h => (ns_pos.mpr hI).ne' (by rw [← he,← h]; ring)
  have hstrict := (control rfl hl h₁ h₂ hw).2
  rw [← he,← he'] at hstrict
  have hh : 4*u^3 < 27*v^2 := by
    have ha : (4*u^3)^2 < (27*v^2)^2 := by
      ring_nf at hstrict ⊢
      exact hstrict
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp ha
  have hs : Read s (fun i => ‖S (body b.a b.θ (f i))‖) (27*v^2/(4*u^3)) := by
    refine (((Read.ofNat s 27).mul (hv.pow 2)).div
      ((Read.four s).mul (hu.pow 3)) (by positivity)).congr ?_
    filter_upwards with i
    simp only [S,Pencil.index,norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    rfl
  filter_upwards [(Read.one s).lt hs ((one_lt_div (by positivity)).mpr hh),
    hs.finite 1 one_pos] with i hi' h'
  rw [one_mul] at h'
  exact ⟨hi',(le_abs_self _).trans h'⟩

theorem balance (r : b.Zoom s) (hf : ∀ i, f i ∈ b.band i)
    (p : View s (fun _ => b.a) b.j X f (b.θ ∘ f) h z)
    (M : Sample s (here b f) n X.H 0 X.P h z)
    {v : ℕ → Velocity} {ℓ : ℕ → ℝ} (g : (∃ σ, Optics.Fast s v σ) ∨ Rest.Slow s v) :
    ∀ᶠ i in s.u, Guard.Moments (screen (here b f) ℓ v i) := by
  obtain ⟨u,y,w,hx,hm⟩ := fit r hf p M
  have h₀ : ∀ᶠ i in s.u, Moments (turn (v i) (Tides.A (here b f i))) := by
    rcases g with ⟨σ,hp⟩|hp
    · filter_upwards [hp.timelike,beam hp hm hx] with i hv hi using transfer_beam hv hi
    have hh := (hp.matrix.mul hm).mul hp.matrix.transpose
    rw [one_mul,Matrix.transpose_one,mul_one] at hh
    exact diagonal_bound hh hx
  filter_upwards [M.valid,h₀] with i hr hi
  rw [screen,Boost.rest,physical_eq hr,Matrix.mul_smul,Matrix.smul_mul]
  exact hi.scale _

end Tilt

end
end Tidal.Letter
