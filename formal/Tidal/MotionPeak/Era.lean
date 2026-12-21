import Tidal.MotionPeak.Agreement

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {β η A : ℝ}
open Tides Sharp

open Transits Sheets

theorem sweeps (ha : Controlled a C) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ γ u, Geodesic a.o γ u →
      (∀ t ∈ arc a i, δ ≤ |sin (γ t)|) → Span a i γ δ := by
  filter_upwards [Transits.verified ha (half_pos hd),narrow ha.tail hd,eventually_gt_atTop 0]
    with i hv hn hi γ u g hs
  have h (t) (ht : t ∈ arc a i) := angular g (g.zero.ge.trans (active ht))
  have hx {t r} (ht : t ∈ arc a i) (hr : r ∈ arc a i) (hl : t ≤ r) :
      |γ t-γ r| ≤ |epoch a.o r-epoch a.o t| := by
    apply le_trans _ (le_abs_self _)
    rw [← neg_sub_neg (epoch a.o t) (epoch a.o r)]
    apply Liouville.variation (g := fun t => -epoch a.o t) hl
    intro x hx
    have hc : x ∈ arc a i := ⟨ht.1.trans hx.1,hx.2.trans hr.2⟩
    obtain ⟨_,he,hm⟩ := h x hc
    exact ⟨_,_,he,(Sheets.depoch (active hc)).neg,by simpa using hm⟩
  refine ⟨hd,hi.ne',hv,hs,fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt,?_,hn⟩
  intro t ht r hr
  rcases le_total t r with hl|hl
  · exact hx ht hr hl
  rw [abs_sub_comm,abs_sub_comm (epoch ..)]
  exact hx hr ht hl

theorem era (ha : Controlled a C) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ γ u, Geodesic a.o γ u →
      (∀ t ∈ arc a i, δ ≤ |sin (γ t)|) →
      let t := peak a γ i
      let A := scalar a.o t (γ t)
      let r := hit a γ false i
      Pass a i γ r ∧ t < r ∧
      (A < 3/10 ↔ ∃ y, Ended a i γ y) ∧
      ∀ y, Ended a i γ y → r < y ∧ y < peak a γ (i+1) ∧
        (A < 1/(9*√2) ↔ 27/2 < (S (body a γ y)).re) := by
  obtain ⟨L,hL⟩ := decisions C
  filter_upwards [sweeps ha hd,late ha 96 hd,before ha hd,(a.diverges.comp
    (tendsto_sub_atTop_nat 1)).eventually (eventually_ge_atTop L)]
    with i hi he hb hx γ u g hs
  have h := hi γ u g hs
  have hp := h.negative
  have hh := hL a ha i hx _ _ _ (fall he hs g).summit
  refine ⟨hp,hb γ u g hs _ hp,hh.2.2.2.1.trans
    ⟨fun h₁ => ⟨_,h.positive h₁⟩,fun ⟨_,hy⟩ => (h.detected (b := true) hy).2 rfl⟩,?_⟩
  intro y hy
  obtain ⟨_,_,_,_,_,_,hc⟩ := (still h.test (h.clear hy.1).le).at_end hy.1 hy.2
  refine ⟨h.earlier hp hy,?_,hh.2.2.2.2.trans hc.symm⟩
  have hk := (h.represents (b := true) hy.1).mp hy.2
  rw [hk.2]
  exact (h.interior hk.1).2.trans_le
    (arc_order (Nat.lt_succ_self i) (right_mem_Icc.mpr ((contains a i).1.trans (contains a i).2))
      (inside ..))

end
end Tidal.MotionPeak
