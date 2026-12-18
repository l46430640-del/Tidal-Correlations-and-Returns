import Tidal.Assembly.ExactLoss
import Tidal.Assembly.Solve
import Tidal.Assembly.Length

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open Crossover
open Cluster (budget)
open scoped ENNReal

variable {δ d C σ ρ ε c b : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {f : ℕ → ℕ → ℝ} {l : S} {P : Strategy} {w s k R : ℕ}

/-- No strategy counted here is told when to answer. It receives
both tapes at each round; any wrong, missing or late answer on any
realization counts against its amplitude budget. -/
def feasible (N : Assembly δ d C σ u S) (R w : ℕ) (ρ : ℝ) :=
  {c : ℝ | ∃ b P, ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ α > ρ,
    ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩
      {ε | N.Success P R w ⟨l,hl⟩ ε (budget c b ε)}ᶜ) ≤ ENNReal.ofReal (α*r)}

def cost (N : Assembly δ d C σ u S) (R w : ℕ) (ρ : ℝ) := sInf (N.feasible R w ρ)

theorem Aligned.afford (h : N.Aligned f) {t : ℝ} {risk : ℕ → ℝ}
    (hu : N.Tariff t risk) (hR : 1 < R)
    (hw : 0 < w) (hk : risk k ≤ ρ) :
    2*(w:ℝ)+2*k+t ∈ N.feasible R w ρ := by
  let price := budget (2*(w:ℝ)+2*k+t) 0
  refine ⟨0,Online.predict R false price,?_⟩
  filter_upwards [hu] with l hl
  obtain ⟨he,hp⟩ := hl
  let a : S := ⟨l,he⟩
  refine ⟨he,fun α hα => ?_⟩
  have hv := eventually_nhdsWithin_iff.mp (h.solve a hR)
  obtain ⟨t,ht,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hv.filter_mono nhdsWithin_le_nhds)
  filter_upwards [hp 0 1 one_pos _ (sub_pos.mpr (hk.trans_lt hα)) k w hw 0,
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with r hr hd
  rw [show risk k+(α-risk k) = α by ring] at hr
  refine le_trans (measure_mono ?_) hr
  rintro ε ⟨hε,ha⟩
  exact ⟨hε,fun hg => ha (hh ⟨hε.1,hε.2.trans hd⟩ hg.1 w price hg.2.1 hg.2.2 false)⟩

theorem Aligned.feasible (h : N.Aligned f) (hu : N.Marginal) (hR : 1 < R)
    (hw : 0 < w) (hk : 19*(13/20:ℝ)^k ≤ ρ) :
    2*(w:ℝ)+2*k+20 ∈ N.feasible R w ρ :=
  h.afford hu hR hw hk

def Aligned.centers (h : N.Aligned f) : Rider (Data.first d) × Rider (Data.second d) := by
  let r : Rider (Data.first d) :=
    ⟨π/2,⟨1,0,0,0⟩,by constructor <;> linarith [h.wide,pi_gt_three],
      by norm_num [Particle.Velocity.unit]⟩
  let t : Rider (Data.second d) :=
    ⟨3*π/2,⟨1,0,0,0⟩,by constructor <;> linarith [h.wide,pi_gt_three],
      by norm_num [Particle.Velocity.unit]⟩
  exact ⟨r,t⟩

theorem Aligned.excludes (h : N.Aligned f)
    (hs : N.Success P R w l ε (budget c b ε)) :
    (∀ s, w = s+1 → ε ∉ N.mistakes (Online.ballot P) R s c b (fun _ => univ) l) ∧
    ε ∉ N.failures (Online.guess P) R w 0 c b (fun _ => univ) l := by
  obtain ⟨r,t⟩ := h.centers
  let i : ℕ → Scan.Cut := fun _ => .late
  have hh := hs.2.2 0 r t (Axes.standard _) (Axes.standard _) i i
  constructor
  · rintro s rfl ⟨_,_,_,_,n,_,j,ho,hj⟩
    have he := hj 0 r t (Axes.standard _) (Axes.standard _) i i
    dsimp only at he
    rw [hh.ballot ho (n+s+1)] at he
    norm_num at he
  rintro ⟨_,_,_,_,hj⟩
  have he := hj 0 r t (Axes.standard _) (Axes.standard _) i i
  dsimp only at he
  rw [hh.guess] at he
  norm_num at he

private theorem obstruct {β : ℝ} (hp : 0 < volume S)
    (hρ : ρ ∈ Ioo (0:ℝ) β) (hc : c ∈ N.feasible R w ρ)
    (F : ℝ → Strategy → ℝ → Set ℝ)
    (hl : ∀ b P, ∀ᵐ l ∂volume.restrict S, ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (β*r) ≤ volume (Ioo 0 r ∩ F b P l))
    (he : ∀ {b P} {l : S} {ε}, N.Success P R w l ε (budget c b ε) → ε ∉ F b P l) :
    False := by
  obtain ⟨b,P,hP⟩ := hc
  have : NeZero (volume.restrict S) :=
    ⟨fun he => hp.ne' (by simpa using congrArg (fun μ : Measure ℝ => μ univ) he)⟩
  obtain ⟨l,⟨ha,hu⟩,hd⟩ := (hP.and (hl b P)).exists
  obtain ⟨α,hα,hα'⟩ := exists_between hρ.2
  obtain ⟨r,hr,hb,hr'⟩ := (hd.and_eventually ((hu α hα).and self_mem_nhdsWithin)).exists
  have hx : 0 < r := hr'
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (hρ.1.trans hρ.2) hx) |>.mpr
    (mul_lt_mul_of_pos_right hα' hx)).not_ge
  refine hr.trans ((measure_mono ?_).trans hb)
  rintro ε ⟨hε,hm⟩
  exact ⟨hε,fun hs => he hs hm⟩

theorem Aligned.necessary (h : N.Aligned f) (hl : N.Priority) (hp : 0 < volume S)
    (hR : 1 < R) (hρ : ρ ∈ Ioo (0:ℝ) (1/2)) (hc : c ∈ N.feasible R (s+1) ρ) :
    2*((s:ℝ)+1) < c := by
  by_contra! hv
  obtain ⟨β,hβ,hβ'⟩ := exists_between hρ.2
  apply obstruct hp ⟨hρ.1,hβ⟩ hc
    (fun b P => N.mistakes (Online.ballot P) R s c b (fun _ => univ))
  · intro b P
    filter_upwards [hl (Online.ballot P) R hR s c hv b _ (fun _ _ =>
      show RightFull univ by simp [RightFull])] with l hd
    exact hd β ⟨hρ.1.trans hβ,hβ'⟩
  exact fun hs => (h.excludes hs).1 s rfl

/-- Predicting both dates entails predicting the length date alone. -/
theorem Aligned.strict (h : N.Aligned f) (hl : N.Obstruction) (hp : 0 < volume S)
    (hR : 1 < R) (hρ : ρ ∈ Ioo (0:ℝ) (1/2)) (hc : c ∈ N.feasible R w ρ) :
    2*((w:ℝ)+1) < c := by
  by_contra! hv
  obtain ⟨β,hβ,hβ'⟩ := exists_between hρ.2
  apply obstruct hp ⟨hρ.1,hβ⟩ hc (fun b P => N.missed (fun _ => P) R w 0 c b (fun _ => univ))
  · intro b P
    filter_upwards [hl (fun _ => P) R hR w 0 c hv b _ (fun _ _ =>
      show RightFull univ by simp [RightFull])] with l hd
    exact hd β ⟨hρ.1.trans hβ,hβ'⟩
  rintro b P l ε hs ⟨_,_,_,_,he⟩
  obtain ⟨r,t⟩ := h.centers
  let i : ℕ → Scan.Cut := fun _ => .late
  exact he 0 r t (Axes.standard _) (Axes.standard _) i i
    (hs.2.2 0 r t (Axes.standard _) (Axes.standard _) i i).counted

theorem Aligned.surcharge (h : N.Aligned f) (hl : N.ExactLoss) (hp : 0 < volume S)
    (hR : 1 < R) (hρ : ρ ∈ Ioo (0:ℝ) (249/500*Spelling.peak s)) (hc : c ∈ N.feasible R w ρ) :
    2*((w:ℝ)+s+1) < c := by
  by_contra! hv
  exact obstruct hp hρ hc (fun b P => N.failures (Online.guess P) R w 0 c b (fun _ => univ))
    (fun b P => hl (Online.guess P) R hR w s c hv b _ (fun _ _ =>
      show RightFull univ by simp [RightFull]))
    (fun hs => (h.excludes hs).2)

end
end Tidal.Letter.Assembly
