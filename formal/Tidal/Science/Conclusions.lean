import Tidal.Science.Experiment

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover Selection Domain
open scoped ENNReal Classical

/-! The same two observers in every experiment. The left log
is common to all amplitudes. The right one, at zero amplitude,
has exactly the same word and the same inter-bit counts. -/

variable {δ d C σ l q c x y t s ε : ℝ} {u : Flux.Base} {D : Set ℝ} {a : Train}
variable {v w : Particle.Velocity}

namespace Experiment
variable (e : Experiment δ d C σ l c u D)

def Printed (b : Logbook (u 0) C (Selection.record u l))
    (r : ∀ ε, Logbook (u 0) C (phases u l D ε)) :=
  e.Left b ∧ ∀ ε, e.Right ε (r ε)

theorem observe (hx : x ∈ Data.first d) (hy : y ∈ Data.second d) (hv : v.unit) (hw : w.unit) :
    ∃ (b : Logbook (u 0) C (Selection.record u l)) (r : ∀ ε, Logbook (u 0) C (phases u l D ε)),
      e.Printed b r ∧ b.θ 0 = x ∧ b.start = v ∧ ∀ ε, (r ε).θ 0 = y ∧ (r ε).start = w := by
  obtain ⟨b,hb,hx',hv'⟩ := e.base.2 x (Or.inl hx) v hv
  choose r hr hy' hw' using fun ε => (e.train ε).2 y (Or.inr hy) w hw
  exact ⟨b,r,⟨⟨hb,hx'.symm ▸ hx⟩,fun ε => ⟨hr ε,(hy' ε).symm ▸ hy⟩⟩,
    hx',hv',fun ε => ⟨hy' ε,hw' ε⟩⟩

variable {e}
  {b : Logbook (u 0) C (Selection.record u l)}
  {r : ∀ ε, Logbook (u 0) C (phases u l D ε)}

theorem Printed.remote (p : e.Printed b r) (ε : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ¬connected (e.space ε) (b.point t) ((r ε).point s) ∧
    ¬connected (e.space ε) ((r ε).point s) (b.point t) :=
  e.separated p.1 (p.2 ε) ht hs

theorem Printed.original (p : e.Printed b r) :
    b.word = (r 0).word ∧ b.length = (r 0).length ∧
    ∀ K > 0, |passages b K - passages (r 0) K| ≤ 2 := by
  rw [b.word_eq,(r 0).word_eq,b.digits,(r 0).digits]
  refine ⟨congrArg bits e.selection.law.zero.symm,congrArg digit e.selection.law.zero.symm,
    fun _ hk => frozen _ _ (p.1.1.trans (p.2 0).1.symm) hk⟩

theorem Printed.split (p : e.Printed b r) :
    (b.word = (r 0).word ∧ b.length = (r 0).length ∧
      ∀ K > 0, |passages b K - passages (r 0) K| ≤ 2) ∧
    (∀ ε ∈ D, ∀ i j a d, Tendsto (frequency b (r ε) i j a d) atTop (𝓝 (1/4))) ∧
    (∀ ε ∈ D, ∀ τ > 0, Divergence b (r ε) τ) ∧
    TendstoUniformlyOn (fun ε N => unequal b (r ε) N-ramp (horizon ε) N)
      (fun _ => 0) (𝓝[D] 0) (Ioi 0) ∧
    Tendsto (fun ε => first b (r ε)/horizon ε) (𝓝[D] 0) (𝓝 1) := by
  have h := e.selection.law
  exact ⟨p.original,fun ε he i j a d => h.matrix b r ε he a d i j,fun ε he _ ht => h.counts he ht b (r ε),
    h.uniform b r,h.lifetime b r⟩

end Experiment

end
end Tidal.Letter
