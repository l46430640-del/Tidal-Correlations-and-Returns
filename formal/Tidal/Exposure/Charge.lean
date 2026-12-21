import Tidal.Exposure.Ratio

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Exposure
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse Landing
variable {o : Orbit} {a : Train} {s t u v A C r κ : ℝ} {i : ℕ}
  {j : ℕ → ℕ} {x y : ℕ → ℝ}
variable {K : ℝ}

def limit (o : Orbit) (t : ℝ) := log (o.T t)^4

def charge (o : Orbit) (K t : ℝ) :=
  o.T t + variation o t - 2*K^3*(log (o.n t)+log (o.h t))

def weight (o : Orbit) (K t : ℝ) :=
  o.n t + |o.p t| + K^3 * (o.φ t / o.n t + o.j t^2 / o.h t)

theorem dcharge (ht : o.a ≤ t) (K : ℝ) :
    HasDerivAt (charge o K) (weight o K t) t := by
  have hn := (o.flow _ ht).hn.log (o.npos ht).ne'
  have hh := (o.dh ht).log (o.hpos ht).ne'
  convert ((o.dT ht).add (dvariation ht)).sub ((hn.add hh).const_mul (2*K^3)) using 1
  all_goals first | rfl | (unfold weight; ring)

theorem pos (ht : o.a ≤ t) (hk : 0 ≤ K) : 0 < weight o K t := by
  have := o.npos ht
  have := o.φpos ht
  have := o.hpos ht
  unfold weight; positivity

theorem mono (hs : o.a ≤ s) (ht : s ≤ t) (hk : 0 ≤ K) : charge o K s ≤ charge o K t :=
  increasing (a := s) (b := t) (f := charge o K)
    (fun _ h => ⟨_,dcharge (hs.trans h.1) K,(pos (hs.trans h.1) hk).le⟩)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

theorem duration (h : OnLeg a κ (i+1) t)
    (ha : 0 ≤ a.T i) (ht : 0 < a.o.T t) (hn : 2*a.o.n t ≤ a.o.n (a.z i))
    (hl : -(5*log (a.o.T t)) ≤ log (a.o.n t)) :
    variation a.o t - variation a.o a.o.a ≤
      2*(a.o.T t-a.o.T a.o.a) + (log (a.o.φ a.o.a) + 11*log (a.o.T t))/2 +
      6*a.o.age t := by
  have hz := (a.chain i).ordered.le.trans h.mem.1
  obtain ⟨u,hu,he⟩ := trigger (a.starts i) hz ha ht hn
  have hv := (a.starts _).trans hu.1
  have hp := a.o.npos h.active
  have hg := log_le_log (by positivity) he
  rw [log_div (by positivity) ht.ne',log_pow] at hg
  norm_num at hg
  linarith only [early hv,late h,hg,hl,a.o.T_le hv hu.2,rises (a.starts i) hu.1]

theorem logarithms (h : Regular o) :
    ∀ᶠ t in atTop, 2 * (limit o t)^3 *
      ((log (o.n o.a)+log (o.h o.a))-(log (o.n t)+log (o.h t))) ≤ o.T t := by
  have hu := tendsto_log_atTop.comp o.T_atTop
  filter_upwards [h.eventual,hu.eventually (dominates one_pos 13 24),
    hu.eventually (eventually_ge_atTop ((log (o.n o.a)+log (o.h o.a))/2))]
      with t ht he hv
  obtain ⟨ha,hp,hl,_,hn,_⟩ := ht
  have hh := hn.trans (log_le_log (o.npos ha) (o.n_lt ha).le)
  have hg : (log (o.n o.a)+log (o.h o.a))-(log (o.n t)+log (o.h t)) ≤ 12*log (o.T t) := by
    change _ ≤ log (o.T t) at hv
    linarith
  refine (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*(limit o t)^3 by unfold limit; positivity)).trans ?_
  change 24 * log (o.T t)^13 < exp (1*log (o.T t)) at he
  rw [one_mul,exp_log (by linarith : 0 < o.T t)] at he
  unfold limit; linarith

structure Strip (o : Orbit) (κ K t : ℝ) : Prop where
  active : o.a ≤ t
  one : 1 ≤ K
  controls : ∀ u ∈ Icc o.a t, o.h u/o.n u ≤ K
  total : charge o K t - charge o K o.a ≤ 12*Landing.clock o κ t

theorem bounded (h : Series a (fun l => j l+1) C r)
    (hp : ∀ l, 1/2 < a.r (j l)) (hr : Regular a.o)
    (ht : ∀ᶠ l in atTop, OnLeg a κ (j l+1) (y l)) :
    ∀ᶠ l in atTop, Strip a.o κ (limit a.o (y l)) (y l) := by
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [h.top.eventually (eventually_ge_atTop (n+1))] with l hl
    exact Nat.le_of_succ_le_succ hl
  have hy : Tendsto y atTop atTop :=
    tendsto_atTop_mono' _ (ht.mono fun _ hl => hl.mem.1) ((Orbit.sequence_atTop a.chain).comp h.top)
  have hy' := a.o.T_atTop.comp hy
  let c := -3*a.o.T a.o.a + log (a.o.φ a.o.a)/2 + 6*a.o.shift - 12*κ
  filter_upwards [selected h hp ht,ht,(a.diverges.comp hj).eventually (eventually_ge_atTop 0),
    hy.eventually hr.envelope,hy.eventually hr.eventual,hy.eventually (logarithms hr),
    hy'.eventually (eventually_ge_atTop c),
    (tendsto_log_atTop.comp hy').eventually (dominates one_pos 1 6)]
    with l hn hl ha hu hq hm hc hd
  obtain ⟨ho,hT,hL,_,hk,_⟩ := hq
  have hpos : 0 < a.o.T (y l) := by linarith
  have he := duration hl ha hpos hn hk
  refine ⟨ho,one_le_pow₀ hL,hu,?_⟩
  change 6*log (a.o.T (y l))^1 < exp (1*log (a.o.T (y l))) at hd
  rw [one_mul,exp_log hpos,pow_one] at hd
  change c ≤ a.o.T (y l) at hc
  unfold c at hc
  unfold Orbit.age at he
  unfold charge Landing.clock
  linarith only [hc,hd,hL,he,hm]

end
end Tidal.Exposure
