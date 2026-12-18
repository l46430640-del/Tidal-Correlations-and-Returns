import Tidal.Cutoff.Running

open Set Filter Topology Real
namespace Tidal.Cutoff
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical
open Pulse Spectral

/-! A crossing beyond a crest beats every earlier reading on
the other arc, even if the latter observer reached a local maximum
strictly before the last crossing. -/

open Timing Duration

variable {a : Train} {θ η : ℝ → ℝ} {i : ℕ} {t u C δ d τ x y : ℝ}
  {j k : ℕ → ℕ} {w : Schedule a j} {v : Schedule a k}

theorem crest_gap (p : Track a θ C δ) (ht : t ∈ arc a (i+1)) (he : event (body a θ t)) :
    depth a.o (crest a i)+3*a.T i/32 ≤ measure a.o θ t := by
  have hs := p.point ht
  have h1 := hs.above ht he
  have h2 := hs.middle he
  rw [Nat.add_sub_cancel] at h1 h2
  have ha := (a.starts i).trans (top a i).1.1.le
  have hp := controls ha ((begin_succ a i).ge.trans ht.1)
  rw [abs_sub_comm] at hp
  unfold measure
  linarith only [h1,h2,crest_high p.late i,
    (abs_sub_abs_le_abs_sub _ _).trans hp]

theorem old_peak (p : Track a θ C δ) (ht : t ∈ arc a i) :
    peak a.o θ t ≤ depth a.o (crest a i)+a.T i/16 := by
  obtain ⟨u,hu,he,_⟩ := maximum p.cont (active ht)
  obtain ⟨l,hl⟩ := cover (p.launch.le.trans hu.1)
  have hx := hu.2.trans ht.2
  have hy : a.z (l-1) < a.z (i+1) :=
    ((arc_slot hl).1.trans hx).trans_lt (top a i).1.2
  have hi := (zeroes a).lt_iff_lt.mp hy
  have hb := a.time_mono.monotone (show l-1 ≤ i by omega)
  rw [peak,he]
  exact ((p.point hl).below hl).trans (add_le_add (deeper hu.1 hx) (by gcongr))

theorem overtake (p : Track a θ C δ) (q : Track a η C d) (ht : t ∈ arc a i)
    (hu : u ∈ arc a (i+1)) (he : event (body a η u)) : peak a.o θ t < peak a.o η u := by
  have hh := active hu
  have hw : measure a.o η u ≤ peak a.o η u := attains q.cont hh (right_mem_Icc.mpr hh)
  linarith only [old_peak p ht,crest_gap q hu he,hw,(p.late.sizes i).1]

theorem swap (p : Track a θ C δ) (q : Track a η C d)
    (r : Record a j θ w) (s : Record a k η v) (τ : ℝ) (i : ℕ) :
    (p.stream w τ).passage i ≤ (q.stream v τ).passage (i+1) := by
  have hv := v.partialHit
  have hh := s.hit (i+1) (by omega)
  exact Duration.increasing _ (overtake p q (r.hitArc i) hh.1 (.inl hh.2)).le

theorem Track.events (p : Track a θ C δ) (r : Record a j θ w) (hc : Chain a x j C) (τ : ℝ) :
    Tendsto (p.stream w τ).era atTop atTop := by
  have he := (r.prefixTimes hc).2
  have hh : Tendsto (fun i => log τ+peak a.o θ (w.bit i)) atTop atTop := by
    apply tendsto_atTop_add_const_left
    exact tendsto_atTop_mono (fun i => attains p.cont (w.start i)
        (right_mem_Icc.mpr (w.start i))) (p.high.comp he)
  exact tendsto_log_atTop.comp (tendsto_atTop_mono (fun _ => le_max_right 1 _) hh)

theorem bounded_index {f g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (he : ∀ i, g i ≤ f (i+1)) (s : ℝ) : index f s ≤ index g s+1 :=
  Nat.sInf_le ((reached hg s).trans (he _))

theorem synchronized (p : Track a θ C δ) (q : Track a η C d)
    (r : Record a j θ w) (s : Record a k η v) (hc : Chain a x j C) (hd : Chain a y k C)
    (τ L : ℝ) :
    |(p.stream w τ).countAt L-(q.stream v τ).countAt L| ≤ 2 := by
  let f := p.stream w τ
  let g := q.stream v τ
  have h1 := bounded_index (f.passage_top (p.events r hc τ)) (swap p q r s τ) (sL L)
  have h2 := bounded_index (g.passage_top (q.events s hd τ)) (swap q p s r τ) (sL L)
  have hu := f.partialPulse
  have hv := g.partialPulse
  have hh : f.total (sL L) ≤ g.total (sL L)+2 ∧ g.total (sL L) ≤ f.total (sL L)+2 := by
    unfold Stream.total
    change index g.passage _ ≤ index f.passage _+1 at h1
    change index f.passage _ ≤ index g.passage _+1 at h2
    omega
  change |(f.total (sL L):ℝ)-g.total (sL L)| ≤ _
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add'] <;> exact_mod_cast (by first | exact hh.1 | exact hh.2)

end
end Tidal.Cutoff
