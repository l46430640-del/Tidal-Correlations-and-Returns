import Tidal.Landing.Drop
import Tidal.Landing.Origin

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse Takeoff
variable {a : Train} {o : Orbit} {C r κ ν q : ℝ} {j : ℕ → ℕ} {x y : ℕ → ℝ} {m : ℕ}

def target (m : ℕ) (q : ℝ) := 1/(1+(m:ℝ)/2+q)
def margin (q : ℝ) := min (1/32) ((q-1)/2)
def endSpeed (m : ℕ) (q : ℝ) := (m:ℝ)+2*q
def rate (o : Orbit) (t : ℝ) := |o.p t| / o.n t

theorem target_ok (hm : 4 ≤ m) (hq : 1 < q) :
    0 < target m q ∧ target m q < 1/4 ∧ 2 / target m q - 2 = endSpeed m q := by
  have hp : 0 < 1+(m:ℝ)/2+q := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have ht : (4:ℝ) ≤ m := by exact_mod_cast hm
  unfold target endSpeed
  exact ⟨one_div_pos.mpr hp,one_div_lt_one_div_of_lt (by norm_num) (by linarith),
    by rw [div_div_eq_mul_div,div_one]; ring⟩

theorem margin_ok (hq : 1 < q) (m : ℕ) :
    0 < margin q ∧ margin q < 1/4 ∧ (m:ℝ)+2+margin q < endSpeed m q := by
  exact ⟨lt_min (by norm_num) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num),
    by unfold endSpeed margin; linarith [min_le_right (1/32) ((q-1)/2)]⟩

structure Chosen (o : Orbit) (κ ν : ℝ) (m : ℕ) (q : ℝ) (y σ : ℕ → ℝ)
    (s : Bounds.Scale ℕ) : Prop where
  index : s.l = atTop
  large : 4 ≤ m
  goal : 1 < q
  data : Departure s (fun l => clock o κ (y l)) (fun l => twist o (y l))
    (fun l => o.n (y l)) (fun l => rate o (y l)) σ ν {endSpeed m q} m (margin q) (endSpeed m q+1)
  actual : ∀ᶠ l in atTop, o.a ≤ y l ∧ o.s (y l) = σ l * (clock o κ (y l)/4) ∧
    o.p (y l) = -σ l*o.n (y l)*rate o (y l)

theorem Series.choose (h : Series a j C (target m q)) (hm : 4 ≤ m) (he : Even m)
    (hq : 1 < q) (hv : ν ≠ 0) (hp : ∀ᶠ l in atTop, Cuts a κ (j l) (x l) (y l)) :
    ∃ s, Chosen a.o κ ν m q y (fun l => dir a (j l)) s := by
  obtain ⟨hd,hd',hg⟩ := margin_ok hq m
  obtain ⟨hr,hr',hu⟩ := target_ok hm hq
  have hl := hp.mono fun _ hi => hi.last
  have ht := h.reaches hl
  have ht' := Landing.late ht κ
  have hs := h.ratio hl
  rw [hu] at hs
  have hm' : margin q ≤ 1/(64*target m q) := by
    refine (min_le_left _ _).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  refine ⟨scale ht,rfl,hm,hq,⟨by omega,he,hv,hd,hd',ht',(power ht).add
    (Bounds.Bounded.const _ κ),h.size hl,?_,h.lower hl,?_,Near.point hs,?_⟩,?_⟩
  · refine (Bounds.Bounded.const _ (1:ℝ)).mono ?_
    filter_upwards [h.upper hl] with l hh
    rw [norm_one,Real.norm_eq_abs,abs_of_pos hh.1]; exact hh.2
  · filter_upwards [h.depth hp,h.upper hl,ht'.top.eventually (eventually_ge_atTop 0)]
      with l hh hn ha
    refine ⟨hh.trans (mul_le_mul_of_nonneg_right (neg_le_neg hm') ha),hn.1,?_⟩
    rcases (orientation a (j l)).1 with h|h <;> rw [h] <;> norm_num
  · rintro v (rfl : v = endSpeed m q)
    exact ⟨hg,lt_add_one _⟩
  filter_upwards [hp] with l hh
  have hn := a.o.npos hh.last.active
  refine ⟨hh.last.active,?_,?_⟩
  · rw [← hh.quarter]
    rcases (orientation a (j l)).1 with h|h <;> simp [h]
  · rw [rate,← hh.last.speed,inward]
    rcases (orientation a (j l)).1 with h|h <;> rw [h] <;> field_simp

theorem choose (h : Generic.Survey o C) (hm : 4 ≤ m) (he : Even m)
    (hq : 1 < q) (hv : ν ≠ 0) (κ : ℝ) :
    ∃ (a : Train) (j : ℕ → ℕ) (x y : ℕ → ℝ) (s : Bounds.Scale ℕ),
    a.o = o ∧ Series a (fun l => j l+1) (4*C) (target m q) ∧
    (∀ l, 1/2 < a.r (j l)) ∧ (∀ t, a.z 0 ≤ t → Flux.Rough C (State.chart o t)) ∧
    (∀ᶠ l in atTop, Cuts a κ (j l+1) (x l) (y l)) ∧
    Chosen o κ ν m q y (fun l => dir a (j l+1)) s := by
  obtain ⟨hr,hr',_⟩ := target_ok hm hq
  obtain ⟨a,j,rfl,ha,hj,ho⟩ := visits h hr hr'
  obtain ⟨x,y,hxy⟩ := ha.find κ
  obtain ⟨s,hs⟩ := ha.choose hm he hq hv hxy
  exact ⟨a,j,x,y,s,rfl,ha,hj,ho,hxy,hs⟩

end
end Tidal.Landing
