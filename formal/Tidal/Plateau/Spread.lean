import Tidal.Plateau.Interval

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ} {s : Scale ℕ}

namespace Tilt
open Tidal.Frame

/-- The ratio is a function of the complex speciality index alone.
Normalize the trace-free cubic so that its two coefficients coincide. -/
def radii (P : ℂ → Prop) := norm '' {z | P z}
def spanOf (P : ℂ → Prop) := sSup (radii P) / sInf (radii P)
def spread (σ : ℂ) := let d := 27/(4*σ); spanOf (Root d d)

theorem span_eq {P : ℂ → Prop} {u v w a : ℂ} (ha : a ≠ 0) (h : ‖v‖ ≤ ‖w‖)
    (hp : ∀ t, P t ↔ t = a*u ∨ t = a*v ∨ t = a*w) :
    spanOf P = max ‖u‖ ‖w‖ / min ‖u‖ ‖v‖ := by
  have hl : IsLeast (radii P) (‖a‖*min ‖u‖ ‖v‖) := by
    constructor
    · rcases le_total ‖u‖ ‖v‖ with he|he
      · exact ⟨_,(hp _).mpr (.inl rfl),by rw [min_eq_left he,norm_mul]⟩
      exact ⟨_,(hp _).mpr (.inr (.inl rfl)),by rw [min_eq_right he,norm_mul]⟩
    rintro _ ⟨b,hb,rfl⟩
    rcases (hp b).mp hb with rfl|rfl|rfl <;> rw [norm_mul] <;>
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _) <;> grind
  have hh : IsGreatest (radii P) (‖a‖*max ‖u‖ ‖w‖) := by
    constructor
    · rcases le_total ‖u‖ ‖w‖ with he|he
      · exact ⟨_,(hp _).mpr (.inr (.inr rfl)),by rw [max_eq_right he,norm_mul]⟩
      exact ⟨_,(hp _).mpr (.inl rfl),by rw [max_eq_left he,norm_mul]⟩
    rintro _ ⟨b,hb,rfl⟩
    rcases (hp b).mp hb with rfl|rfl|rfl <;> rw [norm_mul] <;>
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _) <;> grind
  rw [spanOf,hh.csSup_eq,hl.csInf_eq,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ha)]

theorem spread_eq {I J u v w : ℂ} (h : Split I J u v w) (hi : I ≠ 0) (hj : J ≠ 0)
    (hle : ‖v‖ ≤ ‖w‖) :
    spread (Pencil.index I J) = max ‖u‖ ‖w‖ / min ‖u‖ ‖v‖ := by
  let k := I/J
  have hi' : k^2*I = 27/(4*Pencil.index I J) := by
    unfold k Pencil.index
    field_simp
  have hj' : k^3*J = 27/(4*Pencil.index I J) := by
    rw [← hi']
    unfold k
    field_simp
  have hk : Split (27/(4*Pencil.index I J)) (27/(4*Pencil.index I J))
      (k*u) (k*v) (k*w) := by
    constructor
    · linear_combination k*h.sum
    · linear_combination k^2*h.pair + hi'
    linear_combination k^3*h.prod + hj'
  exact span_eq (div_ne_zero hi hj) hle fun _ => hk.roots

theorem exact_ratio {r : Polar} {ℓ : ℝ} {V : Velocity} (hr : r.valid) (hl : 0 < ℓ)
    (hv : V.unit) (h : S r ≠ 0) :
    spread (S r) = Spectral.ratio (Boost.rest r ℓ V) := by
  obtain ⟨u,v,w,hs⟩ := sorted (quad (data r)) (cubic (data r))
  have hm : Spectrum (Boost.rest r ℓ V) (factor r ℓ*u) (factor r ℓ*v) (factor r ℓ*w) :=
    fun z => (similar (Boost.orthogonal hv) _ z).trans (full hr hl hs.toSplit z)
  have hi : quad (data r) ≠ 0 := fun he => h (by simp [S,Pencil.index,he])
  have hj : cubic (data r) ≠ 0 := fun he => h (by simp [S,Pencil.index,he])
  exact (spread_eq hs.toSplit hi hj (hs.lower.trans hs.upper)).trans
    (span_eq (P := Eigen _) (factor_ne hr hl) (hs.lower.trans hs.upper) hm).symm

open Sharp

variable {a f g u v w : ℕ → ℝ}

theorem squeeze (h : Fast s a g) (hf : ∀ᶠ i in s.u, |f i| ≤ |g i|) :
    Fast s a f := by
  obtain ⟨c,hc,hg⟩ := small_iff.mp h
  refine small_iff.mpr ⟨c,hc,?_⟩
  filter_upwards [hf,hg] with i hi hu
  rw [abs_mul] at hu ⊢
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans hu

/-- Clipping at a tied level does not amplify the error. -/
theorem clip (hu : Fast s a (fun i => u i-f i)) (hv : Fast s a (fun i => v i-g i))
    (hw : Fast s a w) (he : ∀ᶠ i in s.u, f i-g i ≤ w i) :
    Fast s a (fun i => max (u i) (v i)-g i) ∧
      Fast s a (fun i => min (u i) (v i)-f i) := by
  have hh := (hu.abs.add hv.abs).add hw.abs
  constructor <;> apply squeeze hh <;> filter_upwards [he] with i h <;>
    rw [abs_of_nonneg (by positivity : 0 ≤ |u i-f i|+|v i-g i|+|w i|)] <;>
    grind [abs_eq_max_neg]

theorem residue (h : Fast s a f) (ha : ∀ᶠ i in s.u, s.height i ≤ a i) :
    Read s f 0 := by
  refine small_iff.mpr ⟨1,one_pos,?_⟩
  filter_upwards [h.estimate,ha] with i hi hh
  rw [one_mul]
  exact hi.trans (exp_le_exp.mpr (neg_le_neg hh))

theorem recover_gap {q : ℕ → ℝ} {r c : s.K}
    (hq : Read s q r) (hr : 0 < r)
    (hg : Read s g c) (hc : 0 < c) (ha : ∀ᶠ i in s.u, s.height i ≤ a i)
    (hu : Fast s a (fun i => u i^2-q i^2*g i)) (hv : Fast s a (fun i => v i^2-g i))
    (hn : ∀ᶠ i in s.u, 0 ≤ u i ∧ 0 ≤ v i) :
    Fast s a (fun i => u i/v i-q i) := by
  have hd : Read s (fun i => v i^2) c := by
    simpa only [sub_add_cancel,zero_add] using (residue hv ha).add hg
  refine Fast.cancel ?_ (hq.mul hd) (mul_pos hr hc).ne'
  apply squeeze (hu.sub (hv.mul (hq.pow 2)))
  filter_upwards [hn,(Read.zero s).lt hq hr,(Read.zero s).lt hd hc] with i hi hqi hdi
  have hd' : v i ≠ 0 := fun he => hdi.ne (by rw [he]; ring)
  have he : (u i/v i-q i)*(q i*v i^2) = (u i-q i*v i)*(q i*v i) := by
    field_simp
  rw [he,show u i^2-q i^2*g i-(v i^2-g i)*q i^2 = (u i-q i*v i)*(u i+q i*v i)
    by ring,abs_mul (u i-q i*v i),abs_mul (u i-q i*v i)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (u i-q i*v i))
  rw [abs_of_nonneg (mul_nonneg hqi.le hi.2)]
  exact le_trans (le_add_of_nonneg_left hi.1) (le_abs_self _)

variable {d : ℕ → ℝ} {F G : ℕ → ℂ} {z : Z s.K}

theorem parts :
    CFast s d F ↔ Fast s d (fun i => (F i).re) ∧ Fast s d (fun i => (F i).im) := by
  have aux : ∀ f, CRead s f 0 ↔ Read s (fun i => (f i).re) 0 ∧
      Read s (fun i => (f i).im) 0 :=
    fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩
  simp only [CFast,aux,Fast,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,sub_zero]

theorem same (h : CFast s d (fun i => F i-G i)) (ha : ∀ᶠ i in s.u, s.height i ≤ d i)
    (hg : CRead s G z) : CRead s F z := by
  obtain ⟨hr,hi⟩ := parts.mp h
  have h₀ : CRead s (fun i => F i-G i) 0 := ⟨residue hr ha,residue hi ha⟩
  simpa only [sub_add_cancel,zero_add] using h₀.add hg

theorem product_ne {u v : Z s.K} (hu : 0 < ns u) (h : ns u < ns v) :
    Pencil.prod u v ≠ 0 := by
  have hs : u+v ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he] at h
    exact h.ne (by simp [ns])
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs)
    (ns_pos.mp hu)) (ns_pos.mp (hu.trans h))
end Tilt

end
end Tidal.Letter
