import Tidal.Location.Focus

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! A single exponential rate in the time of the central zero
works simultaneously for both cuts on all the selected arcs. -/

structure Scan (C δ : ℝ) where
  a : Train
  j : ℕ
  good : Controlled a C
  t : ℝ
  θ : ℝ
  arc : t ∈ Pulse.arc a j
  clear : δ ≤ |sin θ|

variable {C δ : ℝ}

def scans (C δ : ℝ) := comap (prev (Scan.a (C := C) (δ := δ)) Scan.j) atTop
def Scan.pose (w : Scan C δ) := Frame.pose w.a.o w.t w.θ
def Scan.q (w : Scan C δ) := (origin w.a w.j).q

theorem start_top (C δ : ℝ) : Tendsto (prev Scan.a Scan.j) (scans C δ) atTop :=
  tendsto_comap

theorem scan_late {P : Scan C δ → Prop} (h : ∀ᶠ w in scans C δ, P w) :
    ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) → P w := by
  obtain ⟨s,hs,hh⟩ := h
  obtain ⟨A,hA⟩ := mem_atTop_sets.mp hs
  exact ⟨A,fun w hw => hh (show w.a.T (w.j-1) ∈ s from hA _ hw)⟩

theorem scan_prior {u : Ultrafilter (Scan C δ)} (hu : ↑u ≤ scans C δ) :
    Prior (onScale ((start_top C δ).mono_left hu)) Scan.a Scan.j C :=
  launch_prior (.of_forall Scan.good) _

theorem scan_window (C : ℝ) (hd : 0 < δ) :
    ∀ᶠ w in scans C δ, event w.pose → Window w.a w.j w.t C := by
  apply ultra
  intro u hu
  exact Ultrafilter.eventually_imp.mpr
    (locate (.of_forall Scan.good) ((start_top C δ).mono_left hu)
      (.of_forall Scan.arc) hd (.of_forall Scan.clear))

def discrepancy (r : Polar) (q : ℝ) :=
  if passage r then (S r).re-Pencil.hit (q^2)
  else if finish r then (S r).re-Pencil.era (q^2) else 0

theorem read_error {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ}
    {x : Core s.K} {t θ : ι → ℝ} {h z : s.K} (p : View s a j x t θ h z) :
    Read s (fun i => discrepancy (atPoint a t θ i) (origin (a i) (j i)).q) 0 := by
  rcases s.u.em (fun i => passage (atPoint a t θ i)) with h|h
  · exact ((p.negative h).2.2.eq_of_sub (read_hit p.read_q p.sweep.ordered) rfl).congr
      (h.mono fun _ hi => by simp only [discrepancy,if_pos hi])
  rcases s.u.em (fun i => finish (atPoint a t θ i)) with e|e
  · exact ((p.positive e).2.2.2.eq_of_sub (read_era p.read_q p.sweep.ordered) rfl).congr
      ((h.and e).mono fun _ hi => by simp only [discrepancy,if_neg hi.1,if_pos hi.2])
  exact (Read.zero s).congr ((h.and e).mono fun _ hi => by simp only [discrepancy,if_neg hi.1,if_neg hi.2])

theorem calibration (C : ℝ) (hd : 0 < δ) :
    ∃ c > 0, ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) →
      |discrepancy w.pose w.q| ≤ exp (-(c*w.a.T w.j)) ∧
      (event w.pose → Window w.a w.j w.t C) := by
  have he : ∃ c > 0, ∀ᶠ w in scans C δ, |discrepancy w.pose w.q| ≤ exp (-(c*w.a.T w.j)) := by
    apply uniform (forward (start_top C δ))
    intro u hu
    have hp := (forward (start_top C δ)).mono_left hu
    let s := onScale hp
    obtain ⟨_,ht,_⟩ := Read.top s
    have e : Epoch s Scan.a Scan.j C := ⟨.of_forall Scan.good,.of_forall fun _ => le_rfl,_,ht⟩
    rcases u.em (fun w => event w.pose) with hv|hv
    · obtain ⟨x,m⟩ := e.base
      obtain ⟨h,z,p⟩ := focus e m (hv.mp ((scan_window C hd).filter_mono hu)) Scan.θ
      exact read_error p
    apply (Read.zero s).congr
    exact hv.mono fun w hw => by
      simp only [discrepancy,if_neg (fun h => hw (.inl h)),if_neg (fun h => hw (.inr h))]
  obtain ⟨c,hc,hh⟩ := he
  exact ⟨c,hc,scan_late (hh.and (scan_window C hd))⟩

end
end Tidal.Pulse
