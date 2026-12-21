import Tidal.Assembly.Unscheduled
import Tidal.Assembly.Bands

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Bell (price)
open Spelling (peak)
open Cluster (budget)

variable {δ d C σ c b B η ε α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S} {R w k L J : ℕ}

abbrev Trial := ℝ → (ℝ → ℂ) → (ℝ → ℂ) → (ℕ → Scan.Cut) → (ℕ → Scan.Cut) →
  ℕ → Option (ℕ × ℕ)

/-- A step on which even choosing the launches after the event
would not rescue the forecast. Both dates exist. -/
def defeated (N : Assembly δ d C σ u S) (P : Trial) (w : ℕ) (l : S) :=
  {ε ∈ N.changes l | N.Splits l ε ∧
    ∀ z (r : Rider (Data.first d)) (t : Rider (Data.second d))
      (f : Axes (N.west l r)) (g : Axes (N.series l t ε)) i j,
      let X := ((N.model z l).world ε).g
      ¬Online.Timely (P ε (f.signal X) (g.signal X) i j) w (N.positions l ε)}

def Loss (N : Assembly δ d C σ u S) (P : Trial) (w : ℕ) (ρ : ℝ) :=
  ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∃ᶠ r in 𝓝[>] (0:ℝ),
    ENNReal.ofReal (ρ*r) ≤ volume (Ioo 0 r ∩ N.defeated P w ⟨l,hl⟩)

/-- A lower bound on failures on the calibrated tapes, after any
restriction to steps of right density one made separately at each base. -/
def Forced (N : Assembly δ d C σ u S) (R w : ℕ) (c ρ : ℝ) :=
  ∀ b (P : Strategy) (D : ℝ → Set ℝ), (∀ l, RightFull (D l)) →
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (ρ*r) ≤ volume (Ioo 0 r ∩ D l ∩
        N.defeated (fun ε => Online.run P R ε (budget c b ε)) w ⟨l,hl⟩)

theorem ExactLoss.forced (h : N.ExactLoss) (hm : MeasurableSet S)
    (hR : 1 < R) (hc : c ≤ 2*((w:ℝ)+k+1)) :
    N.Forced R w c (249/500*peak k) := by
  intro b P D hd
  filter_upwards [ae_restrict_mem hm,h (Online.guess P) R hR w k c hc b D
    (fun _ _ => hd _)] with l hl hh
  refine ⟨hl,hh.mono fun r hr => hr.trans (measure_mono ?_)⟩
  rintro ε ⟨he,ha,_,ht,hs,hq⟩
  refine ⟨⟨he,ha⟩,ht,hs,?_⟩
  intro z r t f g i j _ hv
  have ho := hq z r t f g i j
  dsimp only at ho
  rw [hv.guess] at ho
  norm_num at ho

theorem Obstruction.forced (h : N.Obstruction) (hm : MeasurableSet S)
    (hR : 1 < R) (hc : c ≤ 2*((w:ℝ)+1)) (hα : α ∈ Ioo (0:ℝ) (1/2)) :
    N.Forced R w c α := by
  intro b P D hd
  filter_upwards [ae_restrict_mem hm,h (fun _ => P) R hR w 0 c hc b D
    (fun _ _ => hd _)] with l hl hh
  refine ⟨hl,(hh α hα).mono fun r hr => hr.trans (measure_mono ?_)⟩
  rintro ε ⟨he,ha,_,ht,hs,hq⟩
  exact ⟨⟨he,ha⟩,ht,hs,fun z r t f g i j hv => hq z r t f g i j hv.counted⟩

theorem Forced.calibrated (h : N.Forced R w c α) (P : Strategy) (b : ℝ) :
    N.Loss (fun ε => Online.run P R ε (budget c b ε)) w α := by
  simpa only [Loss,inter_univ] using h b P (fun _ => univ) (by simp [RightFull])

theorem Forced.replay (he : N.Forced R w c α) (h : N.Replay)
    (hR : 1 < R) (P : Bell.LocalRule) {p : ℕ → ℝ}
    (hp : ∀ᶠ a in atTop, p a ≤ price c b a) :
    N.Loss (fun _ => Bell.current R p P) w α := by
  filter_upwards [h R hR,he.calibrated (Bell.simulate R p P)
    (b+2*log (1/Entropy.h)+1)] with l hn hl
  obtain ⟨hl,hh⟩ := hl
  obtain ⟨_,hs⟩ := hn
  obtain ⟨t,ht,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((eventually_nhdsWithin_iff.mp (hs p c b hp w P)).filter_mono nhdsWithin_le_nhds)
  refine ⟨hl,?_⟩
  apply (hh.and_eventually ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds)).mono
  rintro r ⟨hr,hr'⟩
  refine hr.trans (measure_mono ?_)
  rintro ε ⟨he,hm,hε,hq⟩
  have hu := hg ⟨he.1,he.2.trans hr'⟩ hm
  exact ⟨he,hm,hε,fun z r t f g i j hv => hq z r t f g i j (hu z r t f g i j hv)⟩

theorem ExactLoss.calibrated (h : N.ExactLoss) (hm : MeasurableSet S)
    (hR : 1 < R) (P : Strategy) (hc : c ≤ 2*((w:ℝ)+k+1)) (b : ℝ) :
    N.Loss (fun ε => Online.run P R ε (budget c b ε)) w (249/500*peak k) :=
  (h.forced hm hR hc).calibrated P b

theorem Replay.loss (h : N.Replay) (he : N.ExactLoss) (hm : MeasurableSet S)
    (hR : 1 < R) (P : Bell.LocalRule) {p : ℕ → ℝ}
    (hp : ∀ᶠ a in atTop, p a ≤ price c b a) (hc : c ≤ 2*((w:ℝ)+k+1)) :
    N.Loss (fun _ => Bell.current R p P) w (249/500*peak k) :=
  (he.forced hm hR hc).replay h hR P hp

def CommonLoss (N : Assembly δ d C σ u S) (R w : ℕ) (c ρ : ℝ) :=
  ∀ b, (∀ P, N.Loss (fun ε => Online.run P R ε (budget c b ε)) w ρ) ∧
    ∀ p, (∀ᶠ a in atTop, p a ≤ price c b a) →
      ∀ P, N.Loss (fun _ => Bell.current R p P) w ρ

def Unavoidable (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ w k : ℕ, ∀ c ≤ 2*((w:ℝ)+k+1), N.CommonLoss R w c (249/500*peak k)

theorem Replay.unavoidable (h : N.Replay) (he : N.ExactLoss) (hm : MeasurableSet S) :
    N.Unavoidable :=
  fun _ hR _ _ _ hc b =>
    ⟨fun P => he.calibrated hm hR P hc b,fun _ hp P => h.loss he hm hR P hp hc⟩

theorem Loss.mono {ρ ρ' : ℝ} {P : Trial} (h : N.Loss P w ρ) (he : ρ' ≤ ρ) :
    N.Loss P w ρ' := by
  filter_upwards [h] with l hh
  obtain ⟨hl,hh⟩ := hh
  refine ⟨hl,(hh.and_eventually self_mem_nhdsWithin).mono fun r hr => ?_⟩
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he
    (show 0 < r from hr.2).le)).trans hr.1

theorem Unavoidable.measured (h : N.Unavoidable) {f : ℕ → Bool} (hf : FromBits f)
    (hR : 1 < R) (hk : 0 < k) (hc : c ≤ 2*((w:ℝ)+k+1)) :
    ∃ F > (0:ℝ), Tendsto (Spelling.sample f k) atTop (𝓝 F) ∧ N.CommonLoss R w c (2/5*F) := by
  refine ⟨_,Spelling.stationary_pos k,hf.1.1 k,?_⟩
  have hv : 2/5*Spelling.stationary k ≤ 249/500*peak k := by linarith only [(Spelling.density hk).2,Spelling.peak_pos k]
  intro b
  obtain ⟨hh,hl⟩ := h _ hR _ _ _ hc b
  exact ⟨fun P => (hh P).mono hv,fun p hp P => (hl p hp P).mono hv⟩

/-- A bounded second coefficient leaves a uniform positive fraction
of all-launch failures, even if no lead at all is requested. -/
theorem Unavoidable.bounded (h : N.Unavoidable) (c : ℝ) :
    ∃ ρ > (0:ℝ), ∀ R : ℕ, 1 < R → ∀ w, N.CommonLoss R w c ρ := by
  obtain ⟨j,hj⟩ := exists_nat_gt c
  refine ⟨_,mul_pos (by norm_num : (0:ℝ) < 249/500) (Spelling.peak_pos j),fun R hR w => ?_⟩
  exact h _ hR w j c (by linarith [Nat.cast_nonneg (α := ℝ) w, Nat.cast_nonneg (α := ℝ) j])

end
end Tidal.Letter.Assembly
