import Tidal.Sensor.Target

open Set Filter Topology Real
namespace Tidal.Letter.Sensor
open Tides Optics Precision

/-! The error weight can be as close to quadratic as desired. The
budget can be prescribed separately at every radial time. -/

def Subquadratic (p : ℝ → ℝ) :=
  ∀ c > 0, ∃ D > 0, ∀ L ≥ 1, p L ≤ D+c*L^2

theorem Subquadratic.of_limit {p : ℝ → ℝ} (h : ContinuousOn p (Ici 1))
    (hp : Tendsto (fun x => p x / x^2) atTop (𝓝 0)) : Subquadratic p := by
  intro c hc
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds hc))
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 1) (b := a)).exists_bound_of_continuousOn
    (h.mono Icc_subset_Ici_self)
  refine ⟨|M|+1,by positivity,fun L hL => ?_⟩
  rcases le_total L a with h'|h'
  · have ht := hM L ⟨hL,h'⟩
    rw [Real.norm_eq_abs] at ht
    exact ((le_abs_self _).trans (ht.trans (le_abs_self M))).trans
      (by linarith [mul_nonneg hc.le (sq_nonneg L)])
  have ht := (div_lt_iff₀ (by positivity : 0 < L^2)).mp (ha L h')
  exact ht.le.trans (le_add_of_nonneg_left (by positivity))

theorem Subquadratic.pow {p : ℝ} (hp : p < 2) : Subquadratic fun x => x^p := by
  apply of_limit
  · exact continuousOn_id.rpow_const fun x hx => .inl (ne_of_gt (zero_lt_one.trans_le hx))
  refine (tendsto_rpow_atTop (sub_pos.mpr hp)).inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Pi.inv_apply,rpow_sub hx,rpow_two,inv_div]

/-- Every complex target is attained, even requiring all three budgets
at once and preserving the quadratic trace. -/
def Report (N : Mat) {A C x : ℝ} (b : Logbook A C x) (i : ℕ) (z : ℂ)
    (μ : ℝ) (p B : ℝ → ℝ) :=
  Tide N ∧ Precision.invariant N ≠ 0 ∧ special N = z ∧
  ∀ {g}, Actual g b →
    let W := (Axes.standard b).weyl g (b.beat i)
    let D := B (b.w.bit i)
    Guard.Accept W N μ ∧ weight (W-N) ≤ D ∧ p b.start.G * weight (W-N) ≤ D ∧
      Precision.invariant N = Precision.invariant W

theorem Exposed.report {A C x y : ℝ} {I : Set ℝ} {F : Rider I → Logbook A C x} {i : ℕ}
    (h : Exposed F i y) (hf : ∀ r, (F r).start = r.v)
    {μ : ℝ} (hμ : 0 < μ) (z : ℂ)
    {p B : ℝ → ℝ} (hp : Subquadratic p) (hB : ∀ t, 0 < B t) :
    ∃ (r : Rider I) (N : Mat), Report N (F r) i z μ p B := by
  obtain ⟨t,_,_,h⟩ := h
  obtain ⟨K,hK,h⟩ := h z
  have hb := hB t
  let c := B t / (2*K)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨D,hD,hd⟩ := hp c hc
  obtain ⟨L,hL,r,N,hl,ht,_,hn,hn',hs,hw⟩ :=
    ((eventually_ge_atTop (√((D+1)/c))).and (h μ hμ)).exists
  refine ⟨r,N,hn,hn',hs,?_⟩
  intro g H
  obtain ⟨ha,hb',hi⟩ := hw H
  let W := (Axes.standard (F r)).weyl g ((F r).beat i)
  have hw' : 0 ≤ weight (W-N) := sqrt_nonneg _
  have h₁ := (sqrt_le_iff.mp hL).2
  rw [div_le_iff₀ hc] at h₁
  have hu : 1 ≤ r.v.G := (Particle.Velocity.spatial r.unit).1
  have h₂ : max 1 (p r.v.G) ≤ 2*c*L^2 := by
    apply max_le
    · linarith only [hD,h₁]
    linarith only [hd r.v.G hu,h₁,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hu) hl 2) hc.le]
  have h₃ := (mul_le_mul_of_nonneg_right h₂ hw').trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb' (by positivity) :
      2*c*L^2*weight (W-N) ≤ 2*c*K)
  rw [max_mul_of_nonneg _ _ hw',one_mul,show 2*c*K = B t by unfold c; field_simp] at h₃
  dsimp only
  rw [hf,ht]
  exact ⟨ha,(max_le_iff.mp h₃).1,(max_le_iff.mp h₃).2,hi⟩

end Tidal.Letter.Sensor
