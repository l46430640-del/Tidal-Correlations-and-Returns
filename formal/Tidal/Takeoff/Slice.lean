import Tidal.Takeoff.Arc

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Bounds Real
open scoped ContDiff ENat
variable {α : Type*} {s : Scale α} {z : α → Point} {ν : ℝ}
  {A d n g θ : α → ℝ} {K : Set Point} {m k : ℕ} {δ G : ℝ} {f : Point → ℝ}
open Realize

def center (ν : ℝ) (A n : α → ℝ) (z : α → Point) (i : α) : Profile :=
  radial ν (A i) (n i) (z i)

structure Slice (s : Scale α) (A d n : α → ℝ) (ν : ℝ)
    (z : α → Point) (K : Set Point) (m : ℕ) (δ G : ℝ) : Prop extends Arc s z K m δ G where
  positive : 0 < m
  even : Even m
  frequency : ν ≠ 0
  margin : 0 < δ
  small : δ < 1/4
  late : Late s A
  size : Bounds.Bounded s A
  twist : Bounds.Bounded s d
  density : Bounds.Bounded s n
  lower : Away s n
  leg : ∀ᶠ i in s.l, d i ≤ -δ*A i ∧ 0 < n i

namespace Slice
variable (h : Slice s A d n ν z K m δ G)
include h

theorem velocity : ∀ᶠ i in s.l, m+2+δ ≤ speed (z i) ∧ speed (z i) ≤ G := by
  apply h.event (P := fun y => m+2+δ ≤ speed y ∧ speed y ≤ G)
  rintro ⟨r,g,θ⟩ hy
  have hc := (fields_smooth (h.regular _ hy) ν).2.1.continuousAt
  obtain ⟨hr,ht,hg,hG⟩ := h.position _ hy
  change r = 0 at hr
  subst r
  exact hc.eventually (Icc_mem_nhds (by rw [speed_zero ht]; exact hg)
    (by rw [speed_zero ht]; exact hG))

theorem ready : Ready s A (center ν A n z) d m δ G := by
  refine ⟨h.positive,h.even,h.late,h.size,h.twist,h.smooth ν,fun j k _ => h.jets h.size h.density ν j k,
    h.margin,?_,h.lower,fun _ hk => h.slopes h.margin h.frequency h.lower A hk⟩
  obtain ⟨C,hC⟩ := h.uniform (f := height) fun y hy =>
    (fields_smooth (h.regular y hy) ν).1.continuousAt
  have ht := (h.late.top.const_mul_atTop (sub_pos.mpr h.small)).eventually
    (eventually_ge_atTop C)
  filter_upwards [h.leg,h.velocity,hC,ht,h.late.top.eventually (eventually_ge_atTop 0)]
    with i hi hw hf he ha
  simp only [center,radial,row,shift_zero]
  rw [Real.norm_eq_abs,abs_le] at hf
  exact ⟨hw.1,hw.2,by linarith,by linarith,hi⟩

theorem target {J : Set ℝ} (ho : IsOpen J) (hj : ∀ y ∈ K, (y.2.1 - m)/2 ∈ J) :
    ∀ᶠ i in s.l, ∀ q : ℝ, |q - goal (encode m (center ν A n z i) (d i))| ≤
      s.size (-1) i → q ∈ J := by
  let P : Point × ℝ → Prop :=
    fun y => ∀ q, |q - (speed y.1 - m)/2| ≤ y.2 → q ∈ J
  have he : ∀ᶠ i in s.l, P (z i,s.size (-1) i) := by
    apply (h.toNear.prod (Near.point (s.shrinks one_pos))).event
    rintro ⟨⟨r,g,θ⟩,e⟩ ⟨hy,he⟩
    change e = 0 at he
    obtain ⟨hr,ht,_⟩ := h.position _ hy
    change r = 0 at hr
    subst r e
    have hc := (fields_smooth (h.regular _ hy) ν).2.1.continuousAt
    obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hj _ hy))
    have hf : ContinuousAt (fun y : Point × ℝ => (speed y.1 - m)/2) ((0,g,θ),0) :=
      ((hc.comp continuousAt_fst).sub continuousAt_const).div_const _
    have hq := hf.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    simp only [speed_zero ht] at hq
    filter_upwards [hq,continuousAt_snd.eventually (gt_mem_nhds (half_pos hε))]
      with y hy' he' q hq'
    apply hb
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Real.dist_eq] at hy'
    change |q - (g-m)/2| < ε
    change y.2 < ε/2 at he'
    change |q - (speed y.1 - m)/2| ≤ y.2 at hq'
    exact (abs_sub_le q ((speed y.1 - m)/2) _).trans_lt (by linarith)
  filter_upwards [he] with i hi
  simp only [goal,encoded_zero _ _ _ h.positive,center,radial,row,shift_zero]
  exact hi

theorem select {J : Set ℝ} (ho : IsOpen J) (hj : ∀ y ∈ K, (y.2.1 - m)/2 ∈ J)
    (b : α → ℝ) (k : ℕ) :
    ∃ R, 0 < R ∧ ∀ᶠ i in s.l, ∃ w q N B,
      Result (encode m (center ν A n z i) (d i)) (A i) (b i)
        (s.size (-R) i) (s.size R i) δ (s.size (-1) i) k w q N B ∧
      RegularOn (A i) (s.size (-R) i) w ∧ ∀ x ∈ interval (s.size (-R) i), q x ∈ J := by
  obtain ⟨R,hR,he⟩ := h.ready.apply b k (-1)
  refine ⟨R,hR,?_⟩
  filter_upwards [he,h.target ho hj] with i hi hq
  obtain ⟨w,q,N,B,H,H'⟩ := hi
  exact ⟨w,q,N,B,H,H',fun x hx => hq _ (H.accuracy x hx)⟩

end Slice

end
end Tidal.Takeoff
