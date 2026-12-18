import Tidal.Cutoff.Gauge

open Set Filter Topology Real
namespace Tidal.Cutoff
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical
open Pulse Spectral

/-! The single increasing quantity D = -log(R⁴φ)/2 covers
a whole spatial circle. Its increment controls both |Δs| and ΔT. -/

def depth (o : Orbit) (t : ℝ) := -log (Duration.lower o t)/2

variable {o : Orbit} {C t u : ℝ} {θ : ℝ → ℝ}

theorem depth_rate (ht : o.a ≤ t) : HasDerivAt (depth o) (o.h t) t := by
  have hp := (Duration.lower_pos ht).ne'
  convert! (((Duration.dlower ht).log hp).neg.div_const 2) using 1
  field_simp

theorem controls (ht : o.a ≤ t) (hu : t ≤ u) :
    |o.s u-o.s t| ≤ depth o u-depth o t := by
  rw [abs_sub_le_iff]
  have h x (hx : x ∈ Icc t u) := ht.trans hx.1
  constructor
  · exact deriv_compare hu fun x hx => ⟨_,_,(o.flow x (h x hx)).hs,depth_rate (h x hx),
      (le_abs_self _).trans (o.p_lt (h x hx)).le⟩
  have hm := deriv_compare (f := fun x => -o.s x) (g := depth o) hu fun x hx =>
    ⟨_,_,(o.flow x (h x hx)).hs.neg,depth_rate (h x hx),
      (neg_le_abs _).trans (o.p_lt (h x hx)).le⟩
  linarith only [hm]

theorem deeper (ht : o.a ≤ t) (hu : t ≤ u) : depth o t ≤ depth o u :=
  sub_nonneg.mp ((abs_nonneg _).trans (controls ht hu))

theorem root_bound (s x : ℝ) : log (root s x) ≤ |s|/2 := by
  rw [root,log_sqrt (cone_pos ..).le]
  apply div_le_div_of_nonneg_right _ two_pos.le
  rw [log_le_iff_le_exp (cone_pos ..),← cosh_add_sinh,cosh_abs,← abs_sinh]
  unfold cone
  exact sub_le_iff_le_add'.mpr (by
    have hh := neg_le_abs (cos x*sinh s)
    rw [abs_mul] at hh
    linarith only [hh,mul_le_of_le_one_left (abs_nonneg (sinh s)) (abs_cos_le_one x)])

theorem log_lapse (ht : o.a ≤ t) (x : ℝ) :
    log (lapse o t x) = log (root (o.s t) x)-depth o t := by
  rw [depth,Duration.log_lower ht,lapse,
    log_mul (mul_pos (pow_pos (o.rpos ht) 2) (sqrt_pos.mpr (o.φpos ht))).ne' (root_pos ..).ne',
    log_mul (pow_pos (o.rpos ht) _).ne' (sqrt_pos.mpr (o.φpos ht)).ne',log_sqrt (o.φpos ht).le,
    log_pow,Orbit.T]
  push_cast
  ring

theorem log_scale (ht : o.a ≤ t) (hp : 0 < gauge (pose o t (θ t))) :
    0 < K o θ t ∧ log (K o θ t) = log (gauge (pose o t (θ t)))-log (lapse o t (θ t)) := by
  rw [show K o θ t = gauge (pose o t (θ t))/lapse o t (θ t) by
    rw [K,gauge,inverse,div_mul_eq_div_div]]
  exact ⟨div_pos hp (lapse_pos ht _),log_div hp.ne' (lapse_pos ht _).ne'⟩

def coefficient (C : ℝ) := 3+4*|C|

theorem coefficient_pos (C : ℝ) : 0 < coefficient C := by unfold coefficient; positivity

theorem upper (h : Tail o C) (ht : o.a ≤ t) :
    depth o t + o.T t/16 ≤ coefficient C*o.T t*log (o.T t)^3 := by
  have hl := Duration.log_ge_one h ht
  have hp : 0 ≤ o.T t := by linarith only [(h.large _ ht).1]
  have hf : -log (o.φ t) ≤ 8*|C| *o.T t*log (o.T t)^3 := by
    refine (neg_le_abs _).trans (le_trans (show |log (o.φ t)| ≤ 8*C*o.T t*log (o.T t)^3
      from (h.rough _ ht).twist) ?_)
    gcongr
    exact le_abs_self _
  rw [depth,Duration.log_lower ht,coefficient]
  linarith only [hp,hf,le_mul_of_one_le_right hp (one_le_pow₀ hl (n := 3))]

variable {a : Train} {i : ℕ}

theorem Stable.below (hs : Stable a i t (θ t)) (ht : t ∈ arc a i) :
    log (K a.o θ t) ≤ depth a.o t + a.T (i-1)/16 := by
  rw [(log_scale (active ht) hs.pos).2,log_lapse (active ht)]
  linarith only [(abs_le.mp hs.small).2,hs.rim]

theorem Stable.above (hs : Stable a i t (θ t)) (ht : t ∈ arc a i)
    (he : event (pose a.o t (θ t))) :
    depth a.o t-5*a.T (i-1)/32 ≤ log (K a.o θ t) := by
  rw [(log_scale (active ht) hs.pos).2,log_lapse (active ht)]
  linarith only [(abs_le.mp hs.small).1,root_bound (a.o.s t) (θ t),hs.middle he]

theorem Stable.range (hs : Stable a i t (θ t)) (h : Tail a.o C) (ht : t ∈ arc a i) :
    Duration.Range (coefficient C) (a.o.T t) (log (K a.o θ t)) := by
  have hx := active ht
  have hl := (tile (arc_slot ht)).2.1
  have hh := log_le_log (lapse_pos hx (θ t)) ((Duration.lapse_le h hx _).trans
    (mul_le_of_le_one_left (a.o.rpos hx).le ((a.o.n_lt hx).le.trans (h.energy _ hx))))
  have hh' : log (lapse a.o t (θ t)) ≤ -a.o.T t := by simpa [Orbit.T] using hh
  refine ⟨?_,(hs.below ht).trans (le_trans ?_ (upper h hx))⟩
  · rw [(log_scale hx hs.pos).2]
    linarith only [hh',hl,(abs_le.mp hs.small).1,(h.large _ hx).1]
  linarith only [hl]

end
end Tidal.Cutoff
