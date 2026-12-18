import Tidal.Flux.Envelope

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! Section s=0. Estimate two exceptional events before using
the shape parameter at all: unusually small speed, and a twist
which has not yet become exponentially small. -/

theorem square_width (b : ℕ) : width b^2 ≤ scale b := by
  induction b with
  | zero => norm_num [width,scale]
  | succ b ih =>
    rw [show width (b+1) = width b+1 by simp [width],scale,pow_succ (4:ℝ) b]
    have h : width b+1 ≤ width b*2 := by linarith [width_one b]
    have he := pow_le_pow_left₀ (by linarith [width_pos b]) h 2
    unfold scale at ih
    linarith

theorem root_split (b : ℕ) : root b = width b * √(width b) := by
  rw [root,show width b^3 = width b^2 * width b by ring,sqrt_mul (sq_nonneg _),
    sqrt_sq (width_pos _).le]

variable {C : ℝ} {b : ℕ} {x : State}

def High (C : ℝ) (b : ℕ) := log (C/scale b)
def Low (b : ℕ) := log (cut b)

theorem window_width (hc : 1 ≤ C) (b : ℕ) :
    Low b ≤ High C b ∧ High C b-Low b ≤ 7*C*√(width b) := by
  have hp := width_pos b
  have hs := scale_pos b
  have hq : 0 < C := by linarith
  have h1 : High C b-Low b = log C+3*log (width b) := by
    rw [Low,High,cut,log_div hq.ne' hs.ne',log_div one_ne_zero (by positivity),
      log_mul hs.ne' (by positivity),log_pow,log_one]
    push_cast
    ring
  have h2 := log_nonneg hc
  have h3 := log_nonneg (width_one b)
  have hw : 1 ≤ √(width b) := one_le_sqrt.mpr (width_one b)
  have h4 : log (width b) ≤ 2*√(width b) := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
    rw [log_sqrt hp.le] at h
    linarith
  constructor
  · linarith
  linarith only [h1,h4,log_le_sub_one_of_pos hq,
    le_mul_of_one_le_right hq.le hw,le_mul_of_one_le_left (by positivity : 0 ≤ √(width b)) hc]

theorem Envelope.log_n (h : Envelope C b x) :
    x 3 ∈ Icc (Low b) (High C b) := by
  have hh : log (n x) = x 3 := log_exp _
  exact ⟨(log_le_log (cut_pos b) h.density).trans_eq hh,
    hh.ge.trans (log_le_log (exp_pos _) ((n_le _).trans h.energy))⟩

theorem Envelope.p (h : Envelope C b x) : |x 2| ≤ C/scale b := by
  apply le_trans _ h.energy
  apply le_of_sq_le_sq _ (hpos x).le
  rw [sq_abs]
  linarith only [constraint x,sq_nonneg (State.j x),sq_nonneg (2*n x-State.h x),
    show 0 < φ x from exp_pos _]

theorem Envelope.log_high (h : Envelope C b x) (hc : 1 ≤ C) :
    x 4 ≤ 2*C*scale b/width b^2 := by
  have hi : 0 < C := by linarith
  have hw := width_pos b
  have he := h.energy.trans (div_le_self hi.le (scale_one _))
  have hh : φ x ≤ C^2 := by
    linarith only [constraint x,sq_nonneg (State.j x),sq_nonneg (x 2),
      sq_nonneg (2*n x-State.h x), pow_le_pow_left₀ (hpos x).le he 2]
  have hl := log_le_log (show 0 < φ x from exp_pos _) hh
  rw [show log (φ x) = x 4 from log_exp _,log_pow] at hl
  norm_num at hl
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (show x 4 ≤ 2*C by linarith [log_le_sub_one_of_pos hi])
    (sq_nonneg (width b)),mul_le_mul_of_nonneg_left (square_width b) hi.le]

def gate (C : ℝ) (b : ℕ) (V Q : ℝ) :=
  {x : State | x 1 = 0 ∧ Envelope C b x ∧ |x 2| ≤ V ∧ |x 4| ≤ Q}

theorem gate_vol {K : Set State} {V Q : ℝ} (hK : MeasurableSet K) (hw : Wandering K)
    (hc : 1 ≤ C) (hv : 0 < V) (hq : 0 < Q) :
    volume (reaches K (gate C b V Q)) ≤
      ENNReal.ofReal (448*C*V^2*Q*scale b*√(width b)) := by
  obtain ⟨hl,hh⟩ := window_width hc b
  have hs := scale_pos b
  have he : 2*(2*V)*((4*scale b-0)*(V-(-V))*(High C b-Low b)*(Q-(-Q))) ≤
      448*C*V^2*Q*scale b*√(width b) := by
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ V^2*Q*scale b)]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal he)
  refine flux_rect (i := 1) (c := 0) hK hw (by positivity) (by positivity)
    (by linarith) hl (by linarith) ?_
  rintro x ⟨hx,h,hp,ht⟩
  exact ⟨hx,show |x 2| < 2*V by linarith,
    mem_rect ⟨hs.le.trans h.time.1,h.time.2.le⟩ (abs_le.mp hp) h.log_n (abs_le.mp ht)⟩

def slow (C : ℝ) (b : ℕ) := gate C b (cut b) (C*scale b*width b^3)
def hot (C : ℝ) (b : ℕ) := gate C b (C/scale b) (64*C*scale b/width b^2)

theorem slow_rare (hc : 1 ≤ C) : Rare (slow C) := by
  refine ⟨448*C^2,?_⟩
  intro K hK hw b
  have hs := scale_pos b
  have hh := width_pos b
  have hu := sqrt_pos.mpr hh
  apply (gate_vol hK hw hc (cut_pos b) (by positivity : 0 < C*scale b*width b^3)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [root_split,cut]
  field_simp
  nlinarith [sq_sqrt hh.le,width_one b]

theorem hot_rare (hc : 1 ≤ C) : Rare (hot C) := by
  refine ⟨28672*C^4,?_⟩
  intro K hK hw b
  have hs := scale_pos b
  have hh := width_pos b
  have hu := sqrt_pos.mpr hh
  apply (gate_vol hK hw hc (by positivity : 0 < C/scale b)
    (by positivity : 0 < 64*C*scale b/width b^2)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [root_split]
  field_simp
  nlinarith [sq_sqrt hh.le]

end
end Tidal.Flux
