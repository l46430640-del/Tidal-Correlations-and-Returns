import Tidal.Scan.Average

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Scan

variable {A C x : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}
  {b : Logbook A C x} {r : ∀ ε, Logbook A C (Y ε)}
  {u v : ℝ → ℕ → Bool} {m : ℕ}

/-- The first m pairs may be skipped. No observations of them are
needed, provided both series start with the same era number. -/
def Later (D : Set ℝ) (b : Logbook A C x) (r : ∀ ε, Logbook A C (Y ε))
    (m : ℕ) (u v : ℝ → ℕ → Bool) :=
  ∀ ε, ε = 0 ∨ ε ∈ D → u ε = tail m b.word ∧ v ε = tail m (r ε).word

namespace Later
variable (p : Later D b r m u v) (h : Quantitative D b r)
include p h

theorem equal (n : ℕ) :
    ∀ᶠ ε in 𝓝[D] 0, (∀ i < n, u ε i = v ε i) ∧ fraction (u ε) (v ε) n = unequal b (r ε) n := by
  filter_upwards [h.fixed (m+n),self_mem_nhdsWithin] with ε he hε
  obtain ⟨hl,hr⟩ := p ε (.inr hε)
  rw [hl,hr]
  have ha : ∀ i < n, tail m b.word i = tail m (r ε).word i := fun i hi =>
    (he _ (Nat.add_lt_add_left hi _)).1
  exact ⟨ha,(agree ha).trans (agree (u := b.word) (v := (r ε).word)
    fun i hi => (he i (by omega)).1).symm⟩

theorem start :
    ∀ᶠ ε in 𝓝[D] 0, initial (u ε) (v ε) + m = Letter.first b (r ε) := by
  filter_upwards [h.fixed m,h.earliest,self_mem_nhdsWithin] with ε he hh hε
  obtain ⟨hl,hr⟩ := p ε (.inr hε)
  rw [hl,hr]
  have hp := hh.1.1
  have hm : m ≤ Letter.first b (r ε) := le_of_not_gt fun hn => hp (he _ hn).1
  have hs : IsLeast {j | tail m b.word j ≠ tail m (r ε).word j}
      (Letter.first b (r ε)-m) := by
    refine ⟨?_,?_⟩
    · simpa only [mem_ofPred_eq,tail,Nat.add_sub_of_le hm] using! hp
    intro i hi
    exact le_of_not_gt fun h' => hh.1.2 (m+i) (by omega) hi
  rw [initial,hs.csInf_eq,Nat.sub_add_cancel hm]

theorem curve :
    TendstoUniformlyOn
      (fun ε n => fraction (u ε) (v ε) n - max (1-log (1/ε)/Entropy.h/n) 0 / 2)
      (fun _ => 0) (𝓝[D] 0) (Ioi 0) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  have ht : Tendsto (fun n : ℕ => (m:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually_lt_const (half_pos hδ))
  filter_upwards [h.fixed (m+k),self_mem_nhdsWithin,
    Metric.tendstoUniformlyOn_iff.mp h.uniform _ (half_pos hδ)] with ε he hε hu n hn
  have hf := hu _ hn
  rw [Real.dist_eq,zero_sub,abs_neg] at hf ⊢
  rw [one_div,log_inv]
  have hg : |fraction (u ε) (v ε) n-unequal b (r ε) n| < δ/2 := by
    obtain ⟨hl,hr⟩ := p ε (.inr hε)
    rw [hl,hr]
    rcases le_total k n with h'|h'
    · exact (change m n).trans_lt (hk n h')
    rw [agree (u := tail m b.word) (v := tail m (r ε).word) (n := n) (fun i hi => (he (m+i) (by omega)).1)]
    have ht' : unequal b (r ε) n = 0 :=
      agree (u := b.word) (v := (r ε).word) fun i hi => (he i (by omega)).1
    rw [ht',sub_zero,abs_zero]
    exact half_pos hδ
  change |fraction (u ε) (v ε) n - Crossover.ramp (Crossover.horizon ε) n| < δ
  exact (abs_sub_le _ (unequal b (r ε) n) _).trans_lt (by linarith only [hg,hf])

end Later
end Scan

end
end Tidal.Letter
