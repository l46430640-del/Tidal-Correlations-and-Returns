import Tidal.Bell.Reconstruct
import Tidal.Assembly.Retention
import Tidal.Assembly.Displays

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Cluster (budget)
open Bell

variable {δ d C σ c b ε A x y : ℝ} {u : Flux.Base} {S : Set ℝ} {l : S}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {R w : ℕ} {q : ℕ × ℕ}
  {X Y : ℝ → ℂ} {i j : ℕ → Scan.Cut}

/-- Read past answers from the reconstructed calibrated tapes,
including the first one even if it predated the reconstruction. -/
def buffered (R : ℕ) (c b : ℝ) (P : Strategy) : Recorder R (price c (premium b)) :=
  fun ε n F H => if delay ε ≤ n then
    played n fun a => P ε a _ (Online.take a (reconstruct ε (budget c b ε) F))
      (Online.take a (reconstruct ε (budget c b ε) H))
  else none

theorem buffered_timely (P : Strategy) (hR : 1 < R) (hx : Point x) (hy : Point y)
    (hxy : Agree q.2 x y) (hf : Fine R x ε) (hz : budget c b ε ≤ 4*log (m ε))
    (hd : delay ε ≤ min q.1 q.2-w)
    (hp : ∀ n, delay ε ≤ n → n ≤ min q.1 q.2-w →
      Affordable (price c (premium b)) ε (budget c b ε) n)
    (h : Tracked A C d x X i) (g : Tracked A C d y Y j)
    (he : ∀ a : ℕ, 2*log (m ε) ≤ a → Watch.Sampled x ε a (Scan.phase X a) ∧
      Watch.Sampled y ε a (Scan.phase Y a))
    (ht : Online.Timely (Online.run P R ε (budget c b ε) X Y i j) w q) :
    Online.Timely (observe (buffered R c b P) ε X Y i j) w q := by
  apply defer (F := fun n a => P ε a _ (Online.take a (Tape.signal R n ε (budget c b ε) X i))
    (Online.take a (Tape.signal R n ε (budget c b ε) Y j))) ht hd
  · exact fun _ h => if_neg (not_le.mpr h)
  intro n ha hn
  have hm := hp n ha hn
  constructor
  · rw [observe,buffered,if_pos ha]
    rw [reconstruct_eq hR hx hx (fun _ _ => rfl) hf hz hm h (fun a h => (he a h).1),
      reconstruct_eq hR hx hy (hxy.mono (hn.trans ((Nat.sub_le ..).trans (min_le_right ..))))
        hf hz hm g (fun a h => (he a h).2)]
  intro a h
  rw [Online.take_signal h,Online.take_signal h]
  rfl

/-- Conversely, any calibrated strategy can be run on archives priced
by the round. At almost every base the translation works for every
small admissible change and every decision rule. -/
def Emulation (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let s : S := ⟨l,hl⟩
    ∀ (w : ℕ) (c b : ℝ), ∀ᶠ ε in 𝓝[>] 0, ∀ P,
      N.Success P R w s ε (budget c b ε) → N.keeps (buffered R c b P) w s ε

theorem Aligned.emulation (h : N.Aligned v) (hd : 0 < Data.margin d)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) : N.Emulation := by
  intro R hR
  filter_upwards [ae_restrict_mem hm,(Watch.restrict hf.fiber hs hm).pull (fine hR)] with l hl hx
  let s : S := ⟨l,hl⟩
  let f := N.model 0 s
  obtain ⟨U,hU,h₀,h₁⟩ := f.selection.law.controls
  refine ⟨hl,?_⟩
  intro _ w c b
  have ha := (prefix_data f).and (affordable f w c b)
  filter_upwards [hx,budget_cap c b,Sensor.square (u 0) C hd one_pos 0 hU,
    (eventually_nhdsWithin_iff.mp ha).filter_mono nhdsWithin_le_nhds]
    with ε he hz hv ht P hp
  obtain ⟨⟨hx,hy,hxy,_⟩,hr,hu⟩ := ht hp.1
  refine ⟨hp.1,hp.2.1,?_⟩
  intro z r t F H i j X
  have hpair := h.pairing z s r t
  obtain ⟨h₂,h₃⟩ := h.signals hp.1 z r t F H
  have hi := tracked (hpair.here_all ε F) i h₂
  have hj := tracked (hpair.there_all ε (.inr hp.1) H) j h₃
  refine buffered_timely P hR hx hy hxy he hz hr hu hi hj ?_ (hp.2.2 z r t F H i j)
  intro a hcal
  obtain ⟨_,_,_,⟨h₄,h₅⟩,hn,e⟩ := h₂ a
  obtain ⟨_,_,_,⟨h₆,h₇⟩,hm,g⟩ := h₃ a
  rw [e,g]
  exact ⟨hv _ hcal h₀ h₄ h₅ _ hn,hv _ hcal (h₁ ε (.inr hp.1)) h₆ h₇ _ hm⟩

theorem Emulation.subset {α : ℝ} (h : N.Emulation) (hR : 1 < R) :
    N.feasible R w α ⊆ N.archived R w id α := by
  rintro c ⟨b,P,hP⟩
  refine ⟨premium b,buffered R c b P,?_⟩
  filter_upwards [hP,h R hR] with l hl he
  obtain ⟨hl,hp⟩ := hl
  obtain ⟨_,hh⟩ := he
  obtain ⟨t,ht,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh w c b)
  refine ⟨hl,fun β hβ => ?_⟩
  filter_upwards [hp β hβ,(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with r hv hr
  refine (measure_mono ?_).trans hv
  exact fun _ hh => ⟨hh.1,fun hn => hh.2 (hu ⟨hh.1.1,hh.1.2.trans hr⟩ P hn)⟩

end
end Tidal.Letter.Assembly
