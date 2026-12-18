import Tidal.Window.Rates
import Tidal.Window.Split
import Tidal.Plateau.Scalar

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

namespace Logbook

variable {A C x : ℝ} (b : Logbook A C x) {s : Scale ℕ}

/-- Ratio of remaining lifetimes; the numerator is at the announcement. -/
def compression (i : ℕ) := (b.endTime-b.lead i)/(b.endTime-b.beat i)

/-- Fraction of the remaining lifetime available for a single sample. -/
def share (i : ℕ) := (b.beat i-b.lead i)/(b.endTime-b.lead i)

theorem compression_gt (i : ℕ) : 1 < b.compression i := by
  rw [compression,one_lt_div (sub_pos.mpr (b.beat_in i).2)]
  exact sub_lt_sub_left (b.in_advance i).1 _

theorem share_eq (i : ℕ) : b.share i = 1-1/b.compression i := by
  rw [compression,share,one_div,inv_div,← div_self (sub_pos.mpr (b.lead_in i).2).ne',← sub_div]
  congr 1
  ring

theorem magnify {u : Ultrafilter ℕ} (hu : (↑u : Filter ℕ) ≤ atTop) :
    b.Zoom (fine ((forward b.era.late).mono_left hu)) := by
  have he := fine_epoch (a := fun _ => b.a) (.of_forall fun _ => b.track.toControlled)
    ((forward b.era.late).mono_left hu)
  exact ⟨hu,.of_forall fun _ => le_rfl,he.time⟩

namespace Zoom
variable {b} (r : b.Zoom s) {X : Core s.K}
include r

theorem ends (m : Anchor s (fun _ => b.a) b.j X) :
    Read s (fun i => gauge b.a (b.j i) b.θ (b.w.hit (b.j i))) X.first ∧
    Read s (fun i => gauge b.a (b.j i) b.θ (b.w.bit i)) X.last := by
  have hp := (Tilt.residue r.first_fast r.large).add m.positions.1
  have he := (Tilt.residue r.last_fast r.large).add m.positions.2
  simp only [zero_add,sub_add_cancel] at hp he
  exact ⟨hp,he⟩

theorem inside {f : ℕ → ℝ} (hf : ∀ i, f i ∈ b.band i) :
    ∀ᶠ i in s.u, Span.Running (Duration.left b.a.o b.θ b.v)
      (gauge b.a (b.j i) b.θ) (origin b.a (b.j i)).k (f i) := by
  obtain ⟨X,h,z,n,p,m,l⟩ := (r.visit_at hf).read b.particle
  have hz := p.from_zone (.of_forall fun i => b.in_zone (hf i))
  have he := p.decision.mpr (((Read.one s).half.le p.r
    (.of_forall fun i => (b.chain.right i).le)).lt_of_ne p.branch.symm)
  have hy := p.read_y p.re
  obtain ⟨hl,hr⟩ := r.ends p.toAnchor
  have hm := b.gauge_increasing.filter_mono r.sub
  have hs (i : ℕ) := (b.track.full _).speed _ (b.within_arc (hf i))
  choose w hw using fun i => (hs i).2
  exact Span.running (θ := b.θ) p m l
    (δ := b.d) ⟨b.clear,.of_forall fun i => (hs i).1⟩ b.track.tail b.geodesic hz he
    (hl.le hy (hm.mono fun i hi => hi.monotoneOn (b.first_in i) (hf i) (hf i).1))
    (hy.le hr (hm.mono fun i hi => hi.monotoneOn (hf i) (b.last_in i) (hf i).2))
    (.of_forall hw)

end Zoom

theorem lifetime_rates :
    ∀ᶠ i in atTop, ∀ t ∈ b.band i, Span.Running (Duration.left b.a.o b.θ b.v)
      (gauge b.a (b.j i) b.θ) (origin b.a (b.j i)).k t := by
  let _ : ∀ i, Nonempty (b.band i) := fun i => ⟨⟨_,b.last_in i⟩⟩
  suffices h : ∀ᶠ i in atTop, ∀ t : b.band i, Span.Running (Duration.left b.a.o b.θ b.v)
      (gauge b.a (b.j i) b.θ) (origin b.a (b.j i)).k t by
    exact h.mono fun _ hi t ht => hi ⟨t,ht⟩
  apply lift_forall
  intro u hu p
  exact (b.magnify hu).inside (f := fun i => (p i).1) (fun i => (p i).2)

theorem Zoom.indicates {b : Logbook A C x} {s : Scale ℕ} {X : Core s.K} (r : b.Zoom s)
    {q : ℕ → ℝ} (p : Anchor s (fun _ => b.a) b.j X)
    (hq : Read s q X.q) :
    ∀ᶠ i in s.u, Span.Indicates (q i) (b.compression i) := by
  have ht := p.decision.mpr (((Read.one s).half.le p.r
    (.of_forall fun i => (b.chain.right i).le)).lt_of_ne p.branch.symm)
  obtain ⟨h₀,h₁⟩ := r.ends p
  have hm := Span.compare (Y := fun i => gauge b.a (b.j i) b.θ)
    (D := fun _ => Duration.left b.a.o b.θ b.v) (p := b.w.hit ∘ b.j) (e := b.w.bit)
    p.toValid ht p.read_k hq h₀ h₁ (fun i => (b.ordered i).le) (b.lifetime_rates.filter_mono r.sub)
  filter_upwards [hm,(Read.one s).lt hq p.sweep.ordered,hq.lt (Read.two s) ht] with i hi hl hu'
  exact ⟨⟨hl,hu'⟩,b.compression_gt i,hi.1,hi.2⟩

theorem cut_duration {f : ℕ → ℝ} (hf : ∀ i, f i ∈ b.band i)
    (he : ∀ i, event (body b.a b.θ (f i))) :
    ∀ᶠ i in atTop, Span.Indicates (Spectral.recover (S (body b.a b.θ (f i)))) (b.compression i) := by
  apply ultra
  intro u hu
  have r := b.magnify hu
  obtain ⟨X,h,z,n,p,m,l⟩ := (r.visit_at hf).read b.particle
  exact r.indicates p.toAnchor (p.recover (.of_forall he))

theorem window :
    ∀ᶠ i in atTop, Span.Indicates ((2:ℝ)^b.rank i) (b.compression i) := by
  filter_upwards [b.cut_duration b.last_in (fun i => .inr (b.record.bit i).2)] with i hi
  have he : (2:ℝ)^b.rank i = 1+b.reading i := sub_eq_iff_eq_add'.mp (estimate_rank b.record i)
  rw [Spectral.recover,if_neg (not_lt_of_ge (zero_le_one.trans (b.record.bit i).2.2.le))] at hi
  rwa [he]

theorem signal_bit (i : ℕ) : b.word i = true ↔ (2:ℝ)^b.rank i < √2 := by
  have hq : (2:ℝ)^b.rank i = 1+b.reading i := sub_eq_iff_eq_add'.mp (estimate_rank b.record i)
  rw [hq,add_comm,← lt_sub_iff_add_lt]
  exact decide_eq_true_iff.trans (Ranks.bit_test (b.record.bit i).2.2)

theorem split :
    ∀ᶠ i in atTop, (b.word i = true → b.share i < 499/1000) ∧
      (b.word i = false → 17/100 < b.share i) := by
  filter_upwards [b.window] with i hi
  rw [b.share_eq i]
  refine ⟨fun h => hi.before ((b.signal_bit i).mp h),fun h => hi.after ?_⟩
  rw [← not_lt,← b.signal_bit,h]
  decide

end Logbook

end
end Tidal.Letter
