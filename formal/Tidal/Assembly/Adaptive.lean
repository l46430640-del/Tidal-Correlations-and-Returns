import Tidal.Alert.Critical
import Tidal.Assembly.Prediction
import Tidal.Scale.Order

open Set Filter Topology Real
namespace Tidal
noncomputable section
open BianchiIX Entropy Crossover Letter

namespace Alert

variable {A C d B η x y ε M K : ℝ} {g : Weaver.Metric}
  {b : Logbook A C x} {e : Logbook A C y} {f : Axes b} {t : Axes e}

/-- A local trigger evaluated on the observed count sequence. -/
theorem recorded (hb : Readings g f) (i : ℕ → Scan.Cut) (v : ℝ) :
    First (fun a => v ≤ 2*log (Scale.denominator (Scan.lengths (f.signal g) i) a))
      (tick x v) := by
  rw [hb.digits,b.digits]
  exact tick_first x v

theorem Band.accurate (h : Band A C d B η x y ε M K) :
    Assembly.Accurate A C d B η x y (m ε) M (upper x (m ε) M K) := by
  obtain ⟨hu,hv⟩ := h.leads _ ⟨h.inside.1.trans h.inside.2,le_rfl⟩
  have hr := min_eq_left (show M ≤ 2*m ε by linarith only [h.range.1,h.range.2])
  refine ⟨lt_min hu.early hv.early,h.bits,h.digits,?_,?_⟩ <;>
    intro P Q hP hQ r s hs ht <;> rw [hr]
  · exact (h.success r s ⟨P,hP,hs⟩ ⟨Q,hQ,ht⟩).1
  exact (h.success r s ⟨P,hP,hs⟩ ⟨Q,hQ,ht⟩).2

/-- At the trigger, both sites use their own passage counts; neither
has to wait for the other. The final outputs refer to both actual scans. -/
theorem Band.signals (h : Band A C d B η x y ε M K)
    (hb : Readings g f) (he : Readings g t) (i j : ℕ → Scan.Cut) :
    let v := m ε-M+5*K*log (m ε)
    let a := upper x (m ε) M K
    First (fun n => v ≤ 2*log (Scale.denominator (Scan.lengths (f.signal g) i) n)) a ∧
    First (fun n => v ≤ 2*log (Scale.denominator (Scan.lengths (t.signal g) j) n)) a ∧
    ∀ r s, Rounded A C d B η x M a r → Rounded A C d B η y M a s →
      Scan.Prediction (f.signal g) (t.signal g) a r s (4*exp (-M)) := by
  intro v a
  refine ⟨recorded hb i v,?_,?_⟩
  · rw [show a = upper y (m ε) M K from h.high.symm]
    exact recorded he j v
  rintro r s ⟨P,hP,hr⟩ ⟨Q,hQ,hs⟩
  have hh := h.accurate.signals hb he hP hQ hr hs
  rw [min_eq_left (by linarith only [h.range.1,h.range.2] : M ≤ 2*m ε)] at hh
  exact hh

end Alert

namespace Letter.Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}

def Budgets (N : Assembly δ d C σ u S) :=
  ∀ (l : S) B, ∀ η > 0, ∃ K ≥ 1,
    Alert.Supply (u 0) C (Data.margin d) B η (Selection.record u l) K
      (fun ε => Selection.record u (N.rate l ε)) (N.changes l)

theorem budgets (N : Assembly δ d C σ u S) : N.Budgets := by
  intro l B η hη
  let p := N.model 0 l
  have h := p.selection.law
  obtain ⟨E,hr,hx,_⟩ := h.toShared.control
  obtain ⟨K,hK,hb⟩ := Alert.ruler p hη B
  exact ⟨K,hK,hK,⟨E,hr,hx⟩,m_top.mono_left (nhdsWithin_mono _ h.positive),
    h.toTrack.lifetime,hb.mono fun _ hr _ hi => hr.band hi.1 hi.2⟩

end Letter.Assembly

end
end Tidal
