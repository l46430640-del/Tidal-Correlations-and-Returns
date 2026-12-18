import Tidal.Dial.Radii
import Tidal.Guard.Beam

open Set Filter Topology Real
namespace Tidal.Dial
noncomputable section
open scoped Matrix Classical
open Tides Spectral Optics Residue Tidal.Frame Particle

/-! The roots need not be labelled consistently at modulus ties.
Take the smaller or larger squared modulus only after lifting the cubic. -/

variable {ι : Type} {s : Scale ι} {M : ι → Mat}
  {x y z : Z s.K} {a b : s.K} {f g : ι → ℝ}

theorem clip (ha : Read s f a) (hb : Read s g b) (h : a ≤ b) :
    Read s (fun i => min (g i) (f i)) a ∧ Read s (fun i => max (f i) (g i)) b := by
  rcases s.u.em (fun i => f i ≤ g i) with hh|hh
  · exact ⟨ha.congr (hh.mono fun i hi => (min_eq_right hi).symm),
      hb.congr (hh.mono fun i hi => (max_eq_right hi).symm)⟩
  have h' := hh.mono fun i hi => le_of_not_ge hi
  have he := h.antisymm (hb.le ha h')
  rw [he] at ha ⊢
  exact ⟨hb.congr (h'.mono fun i hi => (min_eq_left hi).symm),
    ha.congr (h'.mono fun i hi => (max_eq_left hi).symm)⟩

theorem limits (hi : CRead s (fun i => I (M i)) (Pencil.pair y z))
    (hj : CRead s (fun i => J (M i)) (Pencil.prod y z))
    (h : x = -(y+z)) (hp : 0 < ns y) (hl : ns y ≤ ns x)
    (hu : ns x ≤ ns z) (hg : ns y < ns z) :
    Read s (fun i => small (M i)) (ns y) ∧
    Read s (fun i => large (M i)) (ns z) ∧
    Read s (fun i => middle (M i)) (ns x) := by
  obtain ⟨v,w,u,hs,hv,hw,hr⟩ := lift_split hi hj
  rw [← h] at hr
  have hv' := hv.normSq
  have hw' := hw.normSq
  have hr' := hr.normSq
  simp only [Complex.normSq_eq_norm_sq] at hv' hw' hr'
  have h₀ := (read_lt hv hw hg).mono fun i hi' => extremes (hs i).cycle.cycle hi'.le
  have h₁ := (clip hv' hr' hl).1.congr (h₀.mono fun i h' => h'.1.symm)
  have h₂ := (clip hr' hw' hu).2.congr (h₀.mono fun i h' => h'.2.symm)
  have hn := mul_pos hp (hp.trans hg)
  have h₃ := hj.normSq.div (h₁.mul h₂) hn.ne'
  rw [Pencil.prod,← h,map_mul,map_mul,mul_assoc,mul_div_cancel_right₀ _ hn.ne'] at h₃
  exact ⟨h₁,h₂,by simpa only [Complex.normSq_eq_norm_sq,middle] using h₃⟩

theorem trace_of (h : MRead s M (diag x y z)) :
    CRead s (fun i => Matrix.trace (M i)) (x+y+z) := by
  simpa only [diag,Matrix.trace_diagonal,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,← add_assoc]
    using (Precision.trace_read h)

theorem coefficients (h : MRead s M (diag x y z)) (hs : x = -(y+z)) :
    CRead s (fun i => I (M i)) (Pencil.pair y z) ∧
    CRead s (fun i => J (M i)) (Pencil.prod y z) := by
  have h₂ := h.mul h
  rw [Guard.mul_diag] at h₂
  have h₃ := h₂.mul h
  rw [Guard.mul_diag] at h₃
  have hi := (trace_of h₂).div (CRead.ofNat s 2) two_ne_zero
  have hj := (trace_of h₃).div (CRead.ofNat s 3) (by norm_num)
  have hi' : (x*x+y*y+z*z)/2 = Pencil.pair y z := by rw [hs,Pencil.pair]; ring
  have hj' : (x*x*x+y*y*y+z*z*z)/3 = Pencil.prod y z := by rw [hs,Pencil.prod]; ring
  rw [hi'] at hi
  rw [hj'] at hj
  simpa only [I,J,pow_succ,pow_zero,one_mul] using And.intro hi hj

variable {ι : Type} {s : Scale ι} {M : ι → Mat}
  {v : ι → Velocity} {c : ι → ℂ} {σ : s.K}
  {x y z : Z s.K} {r k a b L j t : s.K}

def report (c : ι → ℂ) (v : ι → Velocity) (M : ι → Mat) (i : ι) :=
  c i • turn (v i) (M i)

theorem three (h : Pencil.Shape r k a b) (hl : 0 < L)
    (hs : Read s (fun i => small (M i)) (L*b))
    (hb : Read s (fun i => large (M i)) (L*a))
    (hm : Read s (fun i => middle (M i)) (L*j)) :
    Read s (fun i => total (M i)) L ∧ Read s (fun i => q (M i)) r ∧
    Read s (fun i => fraction (M i)) j ∧ Read s (fun i => radius (M i)) (k^2) := by
  have ht := hs.add hb
  rw [← mul_add,add_comm b,h.sum,mul_one] at ht
  have hr := hm.div ht hl.ne'
  rw [mul_div_cancel_left₀ _ hl.ne'] at hr
  have hk := (hs.mul hb).div (ht.pow 2) (pow_ne_zero _ hl.ne')
  rw [mul_mul_mul_comm,← sq,mul_comm b, h.product,mul_div_cancel_left₀ _ (pow_ne_zero 2 hl.ne')] at hk
  refine ⟨ht,?_,hr,hk⟩
  have h₀ := h.positive
  have hq := hb.div hs (by positivity)
  rw [mul_div_mul_left _ _ hl.ne',h.ratio] at hq
  have hp := zero_lt_one.trans h.ordered
  obtain ⟨u,hu,hu',he⟩ := hq.sqrt ((hq.positive (by positivity)).mono fun _ h' => h'.le)
  rwa [← (sq_eq_sq₀ hu' hp.le).mp he]

theorem powers (h : Optics.Fast s v σ) (hm : MRead s M (diag x y z))
    (he : x = -(y+z)) :
    Read s (fun i => power (attenuate (v i) (M i))) (4*ns (x-y)) ∧
      Read s (fun i => power (attenuate (v i) (M i^2))) (4*ns (x-y)*ns z) := by
  have ha := hm.mul hm
  rw [Guard.mul_diag] at ha
  have hh := Guard.power_limit h ha
  have hd : x*x-y*y = (x-y)*(-z) := by rw [he]; ring
  rw [hd,map_mul,← neg_one_mul z,map_mul,show ns (-1:Z s.K) = 1 by simp,
    one_mul,← mul_assoc] at hh
  exact ⟨Guard.power_limit h hm,by simpa only [sq] using hh⟩

end
end Tidal.Dial
