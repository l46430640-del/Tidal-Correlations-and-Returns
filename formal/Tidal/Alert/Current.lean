import Tidal.Alert.Together

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Crossover (First)
open Letter Letter.Sensor
open scoped Classical

variable {C d η b : ℝ}

/-- One stopping rule, using only the current pair of measured centers.
The actual indices are compared on both proper time signals. -/
def Simultaneous (A C d B η b K x y m : ℝ) (L u v : ℕ) :=
  ∀ (g : Weaver.Metric) (e : Logbook A C x) (s : Logbook A C y),
    Site d g e → Site d g s →
    ∀ p q, Series η B b g e L p → Series η B b g s L q →
    ∃ a j, Combined x m b K L u v a j p q ∧
      (let i := max a j
       |2*log (e.continuants i).1-log |p i-q i|-m| ≤ K) ∧
      ∀ (f : Axes e) (t : Axes s), Readings g f → Readings g t →
        ∀ c h, First (fun i => Scan.word (f.signal g) c i ≠ Scan.word (t.signal g) h i) u ∧
          First (fun i => Scan.lengths (f.signal g) c i ≠ Scan.lengths (t.signal g) h i) v

variable {δ σ l c : ℝ} {u : Flux.Base} {D : Set ℝ}

/-- One rounded scalar. Its observer, measurement event and reporting
frame are chosen independently at each sample. -/
def Reading (A C d B η x : ℝ) (a : ℕ) (M p : ℝ) :=
  ∃ (g : Weaver.Metric) (e : Logbook A C x), Site d g e ∧ Sample η B g e a M p

/-- Data are needed only up to a finite bound. Neither that bound nor
the perturbation is an argument of the stopping test in Combined. -/
def Rounds (A C d B η b K x y m : ℝ) (L u v : ℕ) :=
  split Prod.fst x y u ∧ split Prod.snd x y v ∧
  ∀ p q : ℕ → ℝ, (∀ a ∈ Icc L (slot b K m),
    Reading A C d B η x a (power b a) (p a) ∧
    Reading A C d B η y a (power b a) (q a)) →
    ∃ i j, Combined x m b K L u v i j p q

theorem rounds (p : Family δ d C σ l c u D) (B : ℝ)
    (hη : 0 < η) (hb : 0 < b) (hh : b < h) :
    ∃ K > 0, ∃ J, ∀ L ≥ J, ∀ᶠ ε in 𝓝[D] 0,
      let x := Selection.record u l
      let y := phases u l D ε
      Rounds (u 0) C (Data.margin d) B η b K x y (Crossover.m ε) L
        (Crossover.gap x y) (Echo.splitAt x y) := by
  obtain ⟨⟨_,c₁⟩,_,c₂⟩ := joint p
  obtain ⟨H,hH,step₁⟩ := c₁.stop hb
  obtain ⟨G,_,step₂⟩ := c₂.stop hb
  let K := max H G
  have hK : 0 < K := hH.trans_le (le_max_left ..)
  obtain ⟨_,_,h₁⟩ := c₁.rate
  obtain ⟨_,_,h₂⟩ := c₂.rate
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (calibration (u 0) C B p.setup.arcs.buffer hη hb hh c₁.regular)
  refine ⟨K,hK,J,fun L hL => ?_⟩
  filter_upwards [step₁ K (le_max_left ..) L,step₂ K (le_max_right ..) L,
    c₁.early hb hK,c₂.early hb hK,c₁.sites,h₁,h₂]
    with ε r₁ r₂ hj hk hs h₁ h₂ x y
  have hg := h₁ _ hj.1
  have hn := h₂ _ hk.1
  refine ⟨hg.different,hn.different,fun P Q hPQ => ?_⟩
  have valid (i : ℕ) (hi : i ∈ Icc L (slot b K (Crossover.m ε))) :
      Input x y i (P i) (Q i) (power b i) := by
    obtain ⟨⟨_,_,he,hp⟩,_,_,ht,hq⟩ := hPQ i hi
    exact ⟨hJ _ (hL.trans hi.1) hs.1 he _ le_rfl _ hp,
      hJ _ (hL.trans hi.1) hs.2 ht _ le_rfl _ hq⟩
  obtain ⟨a,ha⟩ := r₁ P Q valid
  obtain ⟨j,hj⟩ := r₂ P Q valid
  exact ⟨a,j,combine ha hj hg.different hn.different (lt_min hg.before hn.before) valid⟩

/-- On two fixed launches the same prediction refers to the first
disagreement on the signals indexed by elapsed proper time. -/
theorem Rounds.measured {A B K x y m : ℝ} {L n t : ℕ}
    (r : Rounds A C d B η b K x y m L n t) (hx : Point x) :
    Simultaneous A C d B η b K x y m L n t := by
  intro g e s he ht p q hp hq
  obtain ⟨a,j,hc⟩ := r.2.2 p q fun i hi =>
    ⟨⟨g,e,he,hp i hi.1⟩,g,s,ht,hq i hi.1⟩
  refine ⟨a,j,hc,?_,fun f t hf ht c h => ?_⟩
  · dsimp only
    rw [e.Q_eq hx]
    exact hc.contrast
  rw [hf.bits,ht.bits,hf.digits,ht.digits,e.word_eq,s.word_eq,e.digits,s.digits]
  exact ⟨r.1,r.2.1⟩

theorem simultaneous (p : Family δ d C σ l c u D) (B : ℝ)
    (hη : 0 < η) (hb : 0 < b) (hh : b < h) :
    ∃ K > 0, ∃ J, ∀ L ≥ J, ∀ᶠ ε in 𝓝[D] 0,
      let x := Selection.record u l
      let y := phases u l D ε
      Simultaneous (u 0) C (Data.margin d) B η b K x y (Crossover.m ε) L
        (Crossover.gap x y) (Echo.splitAt x y) := by
  obtain ⟨K,hK,J,hJ⟩ := rounds p B hη hb hh
  obtain ⟨_,hr,hx,_⟩ := p.selection.law.controls
  exact ⟨K,hK,J,fun L hL => (hJ L hL).mono fun _ r => r.measured (hr.point _ hx)⟩

end
end Tidal.Alert
