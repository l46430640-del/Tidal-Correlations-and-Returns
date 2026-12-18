import Tidal.Resolution.Anchor

open Set Filter Topology Real
namespace Tidal.Resolution
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory Crossover
open scoped Classical ENNReal
open Letter (bits)
open Alert (row split)

variable {E D : Set ℝ} {f : ℝ → ℝ} {x y A ε : ℝ} {k : ℕ}

/-- At almost every expansion the same set of increments suffices for
all sufficiently late common cylinders, all block sizes, and all cuts. -/
def Slices (x : ℝ) (Y : ℝ → ℝ) (D : Set ℝ) :=
  ∀ j, ∃ η > 0, ∃ B > 0, ∀ᶠ k in atTop, ∀ ε ∈ D, Crossover.radius x k ≤ ε →
    Agree k x (Y ε) → ∀ u : Trial, span B k ≤ u.N → u.p = shifted x (Y ε) k →
    u.holes ≤ η*u.N → Fair j u

theorem slices {K : ℝ} (h : Fiber E f K) {P : Pair → Prop} (hp : ∀ᵐ p ∂area, P p) :
    ∀ᵐ l ∂volume.restrict E, l ∈ E ∧ ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
      (∀ ε ∈ D, l+ε ∈ E ∧ P (f l,f (l+ε))) ∧ Slices (f l) (fun ε => f (l+ε)) D := by
  obtain ⟨U,hU⟩ := schedule
  filter_upwards [h.transfer hp,h.pull hU.slices] with l hl hs
  obtain ⟨hl,D,hm,hD,hd,ht⟩ := hl
  have hk := h.constant
  have hn (k : ℕ) : 0 ≤ 2*K*(1/size k^10) := by have := size_pos k; positivity
  have hu : ∀ᶠ k in atTop, volume (holes E f l U k) ≤
      ENNReal.ofReal (Crossover.radius (f l) k*(2*K*(1/size k^10))) := by
    filter_upwards [hs] with k ht
    refine (hole_bound h hU ht).trans_eq ?_
    have hz := size_pos k
    congr 1
    unfold Crossover.radius floorSize
    field_simp
  obtain ⟨F,hF,hf,hr,ho⟩ := trim (radius_pos (f l)) hn ((inverse_powers (by decide)).mul_left _)
    hu hd hm
  refine ⟨hl,F,hf,hF.trans hD,hr,fun _ he => ht _ (hF he),?_⟩
  intro j
  obtain ⟨η,hη,B,hB,hb⟩ := hU.tests j
  refine ⟨η,hη,B,hB,?_⟩
  filter_upwards [ho,hb] with k h₁ h₂ ε hε h₃ ha
  have he := (ht ε (hF hε)).1
  have hc := (show Point (f (l+ε)) from h.image _ he).mem k
  unfold cyl at hc
  rw [← same_word.mp ha] at hc
  exact not_exceptional fun h => h₁ ε hε h₃ ⟨⟨hc,h₂ h⟩,he⟩

theorem Shell.bound (hs : Shell A x y ε k) (hA : 1 ≤ A) (hp : 0 < ε) :
    -log A ≤ m ε-Watch.time x k ∧ m ε-Watch.time x k < 4*log (size k) := by
  have hq := Q_pos x k
  have ha := one_pos.trans_le hA
  have h₁ := log_le_log hp hs.lower
  rw [log_mul ha.ne' (len_pos ..).ne'] at h₁
  have ht := size_pos k
  have h₂ := log_lt_log (by positivity) hs.normalized
  rw [log_div one_ne_zero (by positivity),log_one,log_mul (by positivity) hp.ne',
    log_pow,log_pow] at h₂
  push_cast at h₂
  unfold m Watch.time
  constructor <;> linarith only [h₁,h₂,(log_len x k).1]

theorem Shell.starts (hs : Shell A x y ε k) : Crossover.radius x k ≤ ε :=
  (div_lt_iff₀ (pow_pos (size_pos k) 4)).mpr hs.upper |>.le

/-- In particular the first unequal bit need not be assumed to exist. -/
theorem Slices.locate {Y : ℝ → ℝ} (h : Slices x Y D) :
    ∃ B > 0, ∀ᶠ k in atTop, ∀ ε ∈ D, ∀ A, Shell A x (Y ε) ε k →
      gap x (Y ε) ∈ Icc k (k+span B k) ∧ First (differs x (Y ε)) (gap x (Y ε)) := by
  obtain ⟨η,hη,B,hB,hb⟩ := h 3
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with k hk ε he A ha
  apply first_gap ha.bits (Nat.ceil_pos.mpr (mul_pos hB (log_size_pos _)))
  exact (hk ε he ha.starts ha.digits (entire _ _) le_rfl rfl
    (by rw [entire_holes]; exact mul_nonneg hη.le (Nat.cast_nonneg _))).uncut

theorem Shell.predict (hs : Shell A x y ε k) (hA : 1 ≤ A) (hp : 0 < ε) :
    First (fun i => 1 ≤ ε*Q x i^2) (alarm x ε) ∧
    (k:ℝ) ≤ alarm x ε + 1 + log A/log 2 ∧
    alarm x ε ≤ k+2*span (2/log 2) k := by
  have he (i : ℕ) : 1 ≤ ε*Q x i^2 ↔ m ε ≤ Watch.time x i := by
    have hq := Q_pos x i
    rw [← Real.log_le_log_iff one_pos (by positivity),log_mul hp.ne' (by positivity),
      log_pow,log_one]
    push_cast
    unfold m Watch.time
    constructor <;> intro <;> linarith
  let j := span (2/log 2) k
  have hl := log_two_pos
  have ht := (span_bounds (by positivity : 0 ≤ 2/log 2) k).1
  rw [div_mul_eq_mul_div,div_le_iff₀ hl] at ht
  have hf : 1 ≤ ε*Q x (k+2*j)^2 := by
    apply (he _).mpr
    have hu := log_le_log (mul_pos (pow_pos (by norm_num) j) (Q_pos x k)) (Q_growth x k j)
    rw [log_mul (by positivity) (Q_pos _ _).ne',log_pow] at hu
    have hb := (hs.bound hA hp).2
    unfold j Watch.time at *
    linarith only [ht,hb,hu]
  obtain ⟨a,ha,hu⟩ := first_of_bound (P := fun i => 1 ≤ ε*Q x i^2) (a := 0)
    (fun _ h => (Nat.not_lt_zero _ h).elim) (b := k+2*j) ⟨_,le_rfl,hf⟩
  unfold alarm
  rw [first_eq hu]
  refine ⟨hu,?_,ha.2⟩
  rcases le_total a k with hm|hm
  · rw [← sub_le_iff_le_add',le_div_iff₀ hl]
    linarith only [Echo.gain x hm,(he _).mp hu.1,(hs.bound hA hp).1]
  have hg := div_nonneg (log_nonneg hA) hl.le
  linarith only [Nat.cast_le (α := ℝ) |>.mpr hm,hg]

/-- The transition can be located from the initial equal rows alone,
without a second stopping rule involving ε. The density-one set can
enforce any prescribed almost sure pair law at the same time. -/
theorem recorded (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f)
    {P : Pair → Prop} (hp : ∀ᵐ p ∂area, P p) :
    ∀ᵐ l ∂volume.restrict E, l ∈ E ∧ ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
      (∀ ε ∈ D, l+ε ∈ E ∧ P (f l,f (l+ε))) ∧
      let x := f l
      let Y := fun ε => f (l+ε)
      let k := fun ε => shared x (Y ε)
      Slices x Y D ∧ Tendsto (fun ε => (k ε:ℝ)/m ε) (𝓝[D] 0) (𝓝 (1/Entropy.h)) ∧
      ∃ A ≥ (1:ℝ), ∃ B > 0, ∀ᶠ ε in 𝓝[D] 0,
        Shell A x (Y ε) ε (k ε) ∧ gap x (Y ε) ∈ Icc (k ε) (k ε+span B (k ε)) ∧
        First (differs x (Y ε)) (gap x (Y ε)) := by
  obtain ⟨_,hb⟩ := fiber h he hf
  filter_upwards [slices hb hp,shells h he hf] with l hl hs
  obtain ⟨hl,D,hm,hd,hr,hy,hw⟩ := hl
  obtain ⟨A,hA,ha⟩ := hs
  obtain ⟨B,hB,hg⟩ := hw.locate
  have hk := shared_top h hl hd fun _ hε => (hy _ hε).1
  let k := fun ε => shared (f l) (f (l+ε))
  have hu : ∀ᶠ ε in 𝓝[D] 0, Shell A (f l) (f (l+ε)) ε (k ε) := by
    filter_upwards [self_mem_nhdsWithin,hk.eventually ha] with ε hε ht
    exact ht _ (hd hε) (hy _ hε).1 rfl
  refine ⟨hl,D,hm,hd,hr,hy,hw,?_,A,hA,B,hB,?_⟩
  · suffices hv : Tendsto (fun ε => m ε/k ε) (𝓝[D] 0) (𝓝 Entropy.h) by
      simpa only [one_div,inv_div] using hv.inv₀ hpos.ne'
    apply Timing.limit h.regular (Z := fun _ => f l)
      (.of_forall fun _ => mem_image_of_mem _ hl) hk (K := 4)
    filter_upwards [hu,self_mem_nhdsWithin,(size_top.comp hk).eventually
      (eventually_ge_atTop A)] with ε hv hε hA'
    obtain ⟨ha,hb⟩ := hv.bound hA (hd hε)
    have ht : log A ≤ log (size (k ε)) := log_le_log (one_pos.trans_le hA) hA'
    exact abs_le.mpr ⟨by linarith only [ha,ht,log_size_pos (k ε)],hb.le⟩
  filter_upwards [hu,hk.eventually hg,self_mem_nhdsWithin] with ε hv ht hε
  exact ⟨hv,ht _ hε _ hv⟩

end
end Tidal.Resolution
