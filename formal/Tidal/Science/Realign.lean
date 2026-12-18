import Tidal.Science.Pairing
import Tidal.Scan.Edits
import Tidal.Crossover.Change

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The two optimizations are over the observed finite lists.
The indices on the two sides need not coincide. -/

variable {A C x y : ℝ}

theorem best_eq (b : Logbook A C x) (c : Logbook A C y) (n q : ℕ) :
    Scan.best b.word c.word n q = optimum x y n q := by
  unfold Scan.best Scan.attainable optimum
  congr 1
  ext z
  have h (s t : Finset ℕ) : Scan.errors b.word c.word n s t / s.card =
      matched mismatch (x,y) n s t / s.card :=
    deleted_eq b c (fun _ => s) (fun _ => t) n
  simp only [h,attainable,discord_payoff,mem_ofPred_eq]
  constructor
  · rintro ⟨s,hs,t,ht,he,hh,rfl⟩
    refine ⟨⟨n,(x,y),s,t,hs,ht,he⟩,rfl,rfl,?_,rfl⟩
    change (n:ℝ)-s.card ≤ q
    rw [sub_le_iff_le_add]
    exact_mod_cast Nat.sub_le_iff_le_add.mp hh
  rintro ⟨u,hu,rfl,hh,rfl⟩
  refine ⟨u.s,u.left,u.t,u.right,u.equi,?_,by rw [hu]⟩
  rw [Trial.holes,sub_le_iff_le_add] at hh
  exact Nat.sub_le_iff_le_add.mpr (by exact_mod_cast hh)

theorem Law.best {D : Set ℝ} {Y : ℝ → ℝ} (h : Law x Y D)
    (b : Logbook A C x) (c : ∀ ε, Logbook A C (Y ε)) {q : ℕ → ℕ}
    (hq : Tendsto (fun n => (q n:ℝ)/n) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun ε n => Scan.best b.word (c ε).word n (q n) - ramp (horizon ε) n)
      (fun _ => 0) (𝓝[D] 0) (Ioi 0) := by
  simp only [best_eq]
  exact h.toTrack.envelope hq

theorem product_copy {k : ℕ} (F : Marks k → ℝ) :
    Crossover.product (F ∘ duplicate) =
      ∫ q, F (readout (Deviation.record k) q) ∂Ranks.diagonal := by
  have hm : Measurable (fun q => F (readout (Deviation.record k) q)) :=
    (measurable_of_countable F).comp (record_label k).meas
  rw [Ranks.diagonal,integral_map Ranks.mirror_meas.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem duplicate_payoff (b : Logbook A C x) (c : Logbook A C y)
    (hy : y = x) (u : Trial) (hp : u.p.1 = x) {k : ℕ} (F : Marks k → ℝ) :
    payoff u (F ∘ duplicate) = comparisons b c u.N u.s u.s k F := by
  subst y x
  simp only [payoff,meanOn,labels,comparisons,segment_eq]
  rfl

namespace Family
variable {δ d σ l c a e : ℝ} {u : Flux.Base} {D : Set ℝ} {w : ℕ → ℕ → ℝ}
  {v t : Particle.Velocity} {p : Family δ d C σ l c u D}
  {b : Logbook (u 0) C (Selection.record u l)}
  {r : ∀ ε, Logbook (u 0) C (phases u l D ε)}

/-- All complete word statistics, including unbounded length symbols.
The positions to omit in common and the statistic can be chosen last. -/
theorem Pairing.mixture (z : p.Pairing w a e v t b r) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∃ n₀, ∀ᶠ ε in 𝓝[D] 0, ∀ n ≥ n₀, ∀ s ∈ keep η n,
      0 < s.card-(k-1) ∧ ∀ F : Marks k → ℝ, (∀ w, |F w| ≤ 1) →
        |comparisons b (r ε) n s s k F -
          ((1-2*ramp (horizon ε) n)*(∫ q, F (readout (Deviation.record k) q) ∂Ranks.diagonal)
          +2*ramp (horizon ε) n*(∫ q, F (readout (Deviation.record k) q) ∂invariant))| ≤ ρ := by
  have h := p.selection.law
  obtain ⟨_,hr,_,hy⟩ := h.control
  obtain ⟨e',he',_⟩ := h.exists
  obtain ⟨η,hη,hf⟩ := z.adaptive_law _ he' k _ (half_pos hρ)
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp hf
  obtain ⟨ζ,hζ,hg⟩ := h.toTrack.change (fun ε hε => hr.point _ (hy _ hε)) k (half_pos hρ)
  refine ⟨min η ζ,by positivity,n₀+1,?_⟩
  filter_upwards [hg] with ε he n hl s hs
  obtain ⟨hs,hu⟩ := kept.mp hs
  have h₁ := kept.mpr ⟨hs,hu.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))⟩
  obtain ⟨hm,hc⟩ := (hn n (by omega)).1 s h₁ s h₁ rfl (fun _ => rfl)
  refine ⟨hm,fun F hF => ?_⟩
  let u' : Trial := ⟨n,(Selection.record u l,phases u l D ε),s,s,hs,hs,rfl⟩
  have hh := he u' rfl rfl (show 0 < n by omega)
    (hu.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))) F hF
  rw [duplicate_payoff b (r 0) h.zero u' rfl F,product_copy] at hh
  have ht : payoff u' F = comparisons b (r ε) n s s k F := by
    simp only [comparisons,segment_eq]
    rfl
  rw [ht] at hh
  change |comparisons b (r ε) n s s k F - comparisons b (r 0) n s s k F -
    2*ramp (horizon ε) n*((∫ q, F (readout (Deviation.record k) q) ∂invariant)
      - ∫ q, F (readout (Deviation.record k) q) ∂Ranks.diagonal)| ≤ ρ/2 at hh
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp (hc F hF)]

end Family

end
end Tidal.Letter
