import Tidal.Dial.Limits
import Tidal.Dial.Units
import Tidal.Dial.Geometry

open Set Filter Topology Real
namespace Tidal.Dial
noncomputable section
open scoped Matrix Classical
open Tides Spectral Optics Residue Tidal.Frame Particle

variable {ι : Type} {s : Scale ι} {M : ι → Mat}
  {v : ι → Velocity} {c : ι → ℂ} {σ : s.K}
  {x y z Y Z' : Z s.K} {r k a b L j t : s.K}

theorem pair (h : MRead s M (diag x Y Z')) (hs : x = -(y+z))
    (hp : Y = y ∧ Z' = z ∨ Y = z ∧ Z' = y) :
    CRead s (fun i => I (M i)) (Pencil.pair y z) ∧
    CRead s (fun i => J (M i)) (Pencil.prod y z) := by
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact coefficients h hs
  rw [add_comm] at hs
  rw [show Pencil.pair Z' Y = Pencil.pair Y Z' by unfold Pencil.pair; ring,
    show Pencil.prod Z' Y = Pencil.prod Y Z' by unfold Pencil.prod; ring]
  exact coefficients h hs

def fast (N : Mat) := 2*total N ≤ power N

theorem recover (e : Pencil.Shape r k a b) (hl : 0 < L)
    (h : MRead s M (diag x Y Z')) (hs : x = -(y+z))
    (hp : Y = y ∧ Z' = z ∨ Y = z ∧ Z' = y)
    (h₀ : ns y = L*b) (h₁ : ns z = L*a) (h₂ : ns x = L*j)
    (hu : ns y ≤ ns x) (hw : ns x ≤ ns z) :
    Read s (fun i => total (M i)) L ∧ Read s (fun i => q (M i)) r ∧
    Read s (fun i => fraction (M i)) j ∧ Read s (fun i => radius (M i)) (k^2) := by
  have hg : ns y < ns z := by
    rw [h₀,h₁]
    exact mul_lt_mul_of_pos_left (e.gaps.1.trans e.gaps.2) hl
  have hz : 0 < ns y := h₀.symm ▸ mul_pos hl e.positive
  obtain ⟨hi₀,hj₀⟩ := pair h hs hp
  obtain ⟨hL,hA,hB⟩ := limits hi₀ hj₀ hs hz hu hw hg
  rw [h₀] at hL
  rw [h₁] at hA
  rw [h₂] at hB
  exact three e hl hL hA hB

theorem total_eq (d : ℂ) (M : Mat) :
    total (d • M) = ‖d‖^2 * total M := by
  obtain ⟨hs,hl,_⟩ := scale d M
  rw [total,hs,hl,← mul_add,total]

theorem detect (hv : Optics.Fast s v σ)
    (hl : Read s (fun i => total (M i)) L)
    {A} (ha : Read s (fun i => power (attenuate (v i) (M i))) A) (hp : 0 < A) :
    ∀ᶠ i in s.u, fast (report c v M i) := by
  have hh := ((Read.two s).mul hl).mul (hv.inverse.pow 4)
  rw [zero_pow (by decide : 4 ≠ 0),mul_zero] at hh
  filter_upwards [hh.lt ha hp,hv.timelike] with i hi hu
  obtain ⟨hs,hb,_⟩ := rotated (Boost.orthogonal hu) (M i)
  have he : total (turn (v i) (M i)) = total (M i) := by rw [total,turn,hs,hb,total]
  have h₀ : 0 < (Optics.amp (v i))^4 := by unfold Optics.amp; have := hu.1; positivity
  rw [attenuate,Precision.power_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),← pow_mul,show 2*2 = 4 from rfl,mul_comm _ (power _)] at hi
  have hx : 2*total (M i) ≤ power (turn (v i) (M i)) := le_of_mul_le_mul_right hi.le h₀
  rw [fast,report,total_eq,he,Precision.power_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

theorem extract (e : Pencil.Shape r k a b) (hl : 0 < L)
    (hb : Optics.Fast s v σ) (hd : ∀ᶠ i in s.u, c i ≠ 0)
    (h : MRead s M (diag x Y Z')) (hs : x = -(y+z))
    (hp : Y = y ∧ Z' = z ∨ Y = z ∧ Z' = y)
    (h₀ : ns y = L*b) (h₁ : ns z = L*a) (h₂ : ns x = L*j)
    (h₃ : ns Z' = L*(1-t)) (hn : x ≠ Y)
    (hu : ns y ≤ ns x) (hw : ns x ≤ ns z) :
    let N := report c v M
    Read s (fun i => q (N i)) r ∧ Read s (fun i => fraction (N i)) j ∧
    Read s (fun i => radius (N i)) (k^2) ∧ Read s (fun i => axis (N i)) t ∧
    ∀ᶠ i in s.u, fast (N i) := by
  have hi : x = -(Y+Z') := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hs
    rwa [add_comm]
  obtain ⟨hT,hq,hf,hr⟩ := recover e hl h hs hp h₀ h₁ h₂ hu hw
  have hh := (hb.timelike.and hd).mono fun i he => ratios he.1 he.2 (M i)
  obtain ⟨hx,hy⟩ := powers hb h hi
  have hne : 4*ns (x-Y) ≠ 0 :=
    (mul_pos (by norm_num) (ns_pos.mpr (sub_ne_zero.mpr hn))).ne'
  have ht := (Read.one s).sub (hy.div (hx.mul hT) (mul_ne_zero hne hl.ne'))
  rw [mul_div_mul_left _ _ hne,h₃,mul_div_cancel_left₀ _ hl.ne',sub_sub_cancel] at ht
  exact ⟨hq.congr (hh.mono fun i he => he.1.symm),hf.congr (hh.mono fun i he => he.2.1.symm),
    hr.congr (hh.mono fun i he => he.2.2.1.symm),ht.congr (hh.mono fun i he => he.2.2.2.symm),
    detect hb hT hx (mul_pos (by norm_num) (ns_pos.mpr (sub_ne_zero.mpr hn)))⟩

variable {ι : Type} {s : Scale ι} {N : ι → Mat} {f : ι → ℝ}
  {r k a b j t y W : s.K}

theorem root (h : Read s f 1) : Read s (fun i => √(f i)) 1 := by
  obtain ⟨d,hd,h₀,h₁⟩ := h.sqrt ((h.positive one_pos).mono fun _ ha => ha.le)
  rwa [← (sq_eq_sq₀ h₀ zero_le_one).mp (h₁.trans (one_pow 2).symm)]

theorem synchronize {u v : ι → ℝ} (hw : Read s u W) (hp : 0 < W)
    (hf : ∀ᶠ i in s.u, 0 < f i)
    (hi : Read s (fun i => v i/f i^4) W) :
    Read s (fun i => √(√(u i/v i))*f i) 1 := by
  have hh := hw.div hi hp.ne'
  rw [div_self hp.ne'] at hh
  apply (root (root hh)).congr
  filter_upwards [hf] with i h
  rw [div_div_eq_mul_div,mul_div_right_comm,show f i^4 = (f i^2)^2 by ring,
    sqrt_mul' _ (sq_nonneg _),sqrt_sq (sq_nonneg _),sqrt_mul' _ (sq_nonneg _),sqrt_sq h.le]

def intensityAt {R : Type} [Field R] (k y j t : R) :=
  4*k^2*(1-2*y)*(2*j+3*t-1)

theorem infer (hc : 0 < 4-2*j) (he : (1+4*k^2-j)/(4-2*j) = y)
    (hk : Read s (fun i => radius (N i)) (k^2))
    (hj : Read s (fun i => fraction (N i)) j) :
    Read s (fun i => position (N i)) y := by
  rw [← he]
  exact (((Read.one s).add ((Read.four s).mul hk)).sub hj).div
    ((Read.four s).sub ((Read.two s).mul hj)) hc.ne'

theorem run (e : Pencil.Shape r k a b) (ht : 0 < t)
    (hc : 0 < 4-2*j) (he : (1+4*k^2-j)/(4-2*j) = y)
    (hk : Read s (fun i => radius (N i)) (k^2))
    (hj : Read s (fun i => fraction (N i)) j)
    (hν : Read s (fun i => axis (N i)) t)
    (hw : 0 < intensityAt k y j t) (hf : ∀ᶠ i in s.u, 0 < f i)
    (hi : Read s (fun i => power (N i)/f i^4) (intensityAt k y j t)) :
    Read s (fun i => clock (N i)*f i) (Instant.rate k y t) := by
  have hy := infer hc he hk hj
  have hA := (Read.one s).add hν
  have hr : Read s (fun i => rate (N i)) (Instant.rate k y t) :=
    (hA.add ((Read.two s).mul hy)).div
      ((hA.pow 2).sub ((Read.four s).mul hk)) (Instant.gap e ht).ne'
  have hW : Read s (fun i => width (N i)) (intensityAt k y j t) :=
    (((Read.four s).mul hk).mul ((Read.one s).sub ((Read.two s).mul hy))).mul
      ((((Read.two s).mul hj).add ((Read.ofNat s 3).mul hν)).sub (Read.one s))
  have h := (synchronize (v := fun i => power (N i)) hW hw hf hi).mul hr
  rw [one_mul] at h
  exact h.congr (.of_forall fun i => mul_right_comm ..)

end
end Tidal.Dial
