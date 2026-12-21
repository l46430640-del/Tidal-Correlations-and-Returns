import Tidal.Transits.Optical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}
open Sheets

structure Span (a : Train) (i : ℕ) (γ : ℝ → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  late : i ≠ 0
  test : Verified a i (δ/2)
  stays : ∀ t ∈ arc a i, δ ≤ |sin (γ t)|
  motion : ContinuousOn γ (arc a i)
  causal : ∀ t ∈ arc a i, ∀ u ∈ arc a i, |γ t-γ u| ≤ |epoch a.o u-epoch a.o t|
  thin : ∀ t ∈ arc a i, ∀ u ∈ arc a i, |epoch a.o u-epoch a.o t| ≤ δ/2

theorem verified (ha : Controlled a C) (hd : 0 < δ) :
    ∀ᶠ i in atTop, Verified a i δ := by
  obtain ⟨A,hA⟩ := threshold (verify C hd)
  filter_upwards [(a.diverges.comp (tendsto_sub_atTop_nat 1)).eventually (eventually_ge_atTop A)]
    with i hi using hA ⟨a,i,ha⟩ hi

theorem narrow (h : Tail a.o C) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ t ∈ arc a i, ∀ u ∈ arc a i, |epoch a.o u-epoch a.o t| ≤ δ/2 := by
  filter_upwards [tail a (Metric.tendsto_nhds.mp (radius h) (δ/4) (by positivity))]
    with i hi t ht u hu
  rw [← Real.dist_eq]
  exact (dist_triangle_right _ _ (Causal.horizon a.o (a.o.T a.o.a))).trans (by linarith only [hi t ht,hi u hu])

theorem spans (h : Path a.o γ δ) (ha : Controlled a C) :
    ∀ᶠ i in atTop, Span a i γ δ := by
  filter_upwards [verified ha (half_pos h.margin),tail a h.away,tail a h.continuous,
    tail a h.speed,narrow ha.tail h.margin,eventually_gt_atTop 0]
    with i hi hs hc hv hn hk
  refine ⟨h.margin,hk.ne',hi,hs,fun t ht => (hc t ht).continuousWithinAt,?_,hn⟩
  intro t ht u hu
  rcases le_total t u with hh|hh
  · rw [abs_sub_comm]; exact (hv t ht u hh).trans (le_abs_self _)
  rw [abs_sub_comm (epoch ..)]
  exact (hv u hu t hh).trans (le_abs_self _)

namespace Span
variable (h : Span a i γ δ)
include h

theorem clear (ht : t ∈ arc a i) : δ/2 < |sin (γ t)| :=
  (half_lt_self h.pos).trans_le (h.stays _ ht)

theorem connect (ht : t ∈ arc a i) (hu : u ∈ arc a i) :
    ∃ v, |v| ≤ 1 ∧ line a.o t (γ t) v u = γ u ∧
      Through a i (line a.o t (γ t) v) (δ/2) := by
  obtain ⟨v,hv,he⟩ := Sheets.join (h.causal _ ht _ hu)
  refine ⟨v,hv,he,h.test,fun z hz => ⟨?_,v,hv,dline (active hz) _ _ _⟩⟩
  have hm := (abs_sub_abs_le_abs_sub (sin (γ t)) (sin (line a.o t (γ t) v z))).trans
    (abs_sin_sub_sin_le ..)
  rw [abs_sub_comm (γ t),Sheets.line,add_sub_cancel_left,abs_mul] at hm
  have hh := (hm.trans (mul_le_of_le_one_left (abs_nonneg _) hv)).trans (h.thin _ ht _ hz)
  unfold Sheets.line
  linarith only [h.stays _ ht,hh]

theorem unique (ht : face a i b (γ t) t) (hu : face a i b (γ u) u) : t = u := by
  obtain ⟨v,_,he,hv⟩ := h.connect ht.1 hu.1
  apply uniq (b := b) hv
  · rwa [line_origin]
  rwa [he]

theorem earlier (ht : Pass a i γ t) (hu : Ended a i γ u) : t < u := by
  obtain ⟨v,_,he,hv⟩ := h.connect ht.1 hu.1
  refine hv.earlier ⟨ht.1,?_⟩ ⟨hu.1,?_⟩
  · rw [body,line_origin]; exact ht.2
  rw [body,he]; exact hu.2

end Span

end
end Tidal.Transits
