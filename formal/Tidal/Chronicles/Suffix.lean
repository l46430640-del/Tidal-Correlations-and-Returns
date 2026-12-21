import Tidal.Chronicles.Timeline

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

theorem drop {Y : ℕ → ℝ} (h : Gauss Y) (m : ℕ) : Gauss (fun n => Y (m+n)) := by
  intro k F hf hb hc
  have ht : Tendsto (fun n : ℕ => m+n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left ..) tendsto_id
  have hu : Tendsto (fun n : ℕ => (m+n:ℝ)/n) atTop (𝓝 1) := by
    have hh := (tendsto_const_div_atTop_nhds_zero_nat (m:ℝ)).add_const 1
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_div,div_self (by positivity : (n:ℝ) ≠ 0)]
  let S := ∑ i ∈ Finset.range m, F (Transits.block k Y i)
  have hd := (((h k F hf hb hc).comp ht).mul hu).sub (tendsto_const_div_atTop_nhds_zero_nat S)
  rw [mul_one,sub_zero] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he (i : ℕ) : Transits.block k Y (m+i) = Transits.block k (fun i => Y (m+i)) i := by
    ext j
    simp only [Transits.block,Nat.add_assoc]
  simp only [Function.comp_apply,empirical,Finset.sum_range_add,he,Nat.cast_add,S]
  field_simp
  ring

def Ordered (E : Set ℝ) (R : ℕ → ℝ) := StrictMono R ∧ Tendsto R atTop atTop ∧ range R = E

theorem unique {S : ℕ → ℝ} (hr : Ordered E R) (hs : Ordered E S) : R = S := by
  have h (r s : ℕ → ℝ) (ha : Ordered E r) (hb : Ordered E s) : ∀ i, r i ≤ s i := by
    have hu (i : ℕ) : ∃ j, r j = s i := by
      change s i ∈ range r
      rw [ha.2.2,← hb.2.2]
      exact mem_range_self i
    choose j hj using hu
    have hm : StrictMono j := by
      intro u v huv
      rw [← ha.1.lt_iff_lt,hj,hj]
      exact hb.1 huv
    exact fun i => (ha.1.monotone (hm.id_le i)).trans_eq (hj i)
  exact funext fun i => le_antisymm (h _ _ hr hs i) (h _ _ hs hr i)

theorem truncation (hm : Monotone R) (ht : Tendsto R atTop atTop)
    (hs : ∀ᶠ i in atTop, ∀ j > i, R i < R j)
    (he : ∀ᶠ t in atTop, t ∈ E ↔ t ∈ range R) :
    ∀ᶠ t in atTop, Ordered (E ∩ Ici t) (fun n => R (Timing.index R t+n)) := by
  obtain ⟨i,hi⟩ := eventually_atTop.mp hs
  obtain ⟨u,hu⟩ := eventually_atTop.mp he
  filter_upwards [eventually_gt_atTop (R i),eventually_ge_atTop u] with t ht' hu'
  let b := Timing.index R t
  have hb : i < b := (Timing.index_iff hm ht).mpr ht'
  refine ⟨fun j k hj => hi (b+j) (by omega) _ (by omega),
    ht.comp (show Tendsto (fun n => b+n) atTop atTop from
      tendsto_atTop_mono (fun _ => Nat.le_add_left ..) tendsto_id),?_⟩
  ext z
  constructor
  · rintro ⟨k,rfl⟩
    have hh := (Timing.reached ht t).trans (hm (Nat.le_add_right b k))
    exact ⟨(hu _ (hu'.trans hh)).mpr (mem_range_self _),hh⟩
  rintro ⟨hz,hz'⟩
  obtain ⟨j,rfl⟩ := (hu _ (hu'.trans hz')).mp hz
  have hj : b ≤ j := le_of_not_gt fun hl => (Timing.before hl).not_ge hz'
  exact ⟨j-b,congrArg R (Nat.add_sub_of_le hj)⟩

end
end Tidal.Chronicles
