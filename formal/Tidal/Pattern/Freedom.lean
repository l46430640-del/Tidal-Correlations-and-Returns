import Tidal.Pattern.Write

open Set Filter Topology Real
namespace Tidal.Pattern
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits Logbook Marginal)
open Echo (splitAt)
open Watch (time)
open Streak (Sign side)

variable {D H E : Set ℝ} {f : ℝ → ℝ} {l δ : ℝ}
  {u : ℕ → Bool} {r : ℕ → ℕ} {V : ℝ → ℕ → Bool} {T : ℝ → ℕ → ℕ}
  {a b k n : ℕ}

/-- At a common index, any prescribed finite string in a finite alphabet
can start the change of lengths. The unperturbed string may itself be
required to stay constant for b steps. -/
def FreeAt (D : Set ℝ) (u : ℕ → Bool) (r : ℕ → ℕ) (V : ℝ → ℕ → Bool)
    (T : ℝ → ℕ → ℕ) (δ : ℝ) (a b k n : ℕ) :=
  r n = a+1 ∧ (∀ j < b, r (n+j) = a+1) ∧
    ∀ w : Fin k → Fin a, ∃ ε ∈ D, ε ∈ Ioo 0 δ ∧ AtSplit u (V ε) r (T ε) n w

structure Freedom (D : Set ℝ) (u : ℕ → Bool) (r : ℕ → ℕ) (V : ℝ → ℕ → Bool)
    (T : ℝ → ℕ → ℕ) : Prop where
  here : ∀ i, u i = Echo.letter (r i) (u (i+1))
  there : ∀ ε ∈ D, ∀ i, V ε i = Echo.letter (T ε i) (V ε (i+1))
  many : ∀ H, RightFull H → ∀ δ > 0, ∀ a ≥ 3, ∀ b, ∀ k > 0,
    Letter.Span.frequencyAtLeast
      (fun i => ∃ n ∈ Icc (i+1) (i+2), FreeAt (D ∩ H) u r V T δ a b k n)
      (chance a (b+3))

theorem freedom {A C : ℝ} {p : Logbook A C (f l)}
    (hx : Base (f l)) (hb : Marginal p)
    (hr : Echo.Uniform E f) (hl : l ∈ E) (hd : RightFull D)
    (ht : ∀ ε ∈ D, l+ε ∈ E) (hy : ∀ ε ∈ D, Base (f (l+ε)))
    (hu : u = bits (f l)) (hs : r = digit (f l))
    (hv : ∀ ε ∈ D, V ε = bits (f (l+ε))) (hw : ∀ ε ∈ D, T ε = digit (f (l+ε))) :
    Freedom D u r V T := by
  subst u r
  obtain ⟨σ,hσ,_,ha⟩ := Fan.access hr hl hd ht
  refine ⟨Echo.rule hx,fun ε hε i => ?_,fun H hH δ hδ a hm b k hk => ?_⟩
  · rw [hv _ hε,hw _ hε]; exact Echo.rule (hy _ hε) i
  refine Letter.Span.lower_density ?_ (normal hx.typical.1 hb a (b+3))
  obtain ⟨J,hJ⟩ := eventually_atTop.1
    (written hx hσ ha (Streak.full_inter hd hH) (fun ε h => ht ε h.1)
      (fun ε h => hy ε h.1) hm hk hδ)
  filter_upwards [eventually_ge_atTop J] with i hi hi'
  obtain ⟨n,hn,he,hc⟩ := runs hσ hi'
  refine ⟨n,hn,he.2.2,hc,fun w => ?_⟩
  obtain ⟨ε,hε,hh,hv'⟩ := hJ n (hi.trans ((Nat.le_succ _).trans hn.1)) he w
  exact ⟨ε,hε,hh,by rw [hv _ hε.1,hw _ hε.1]; exact hv'⟩

end
end Tidal.Pattern
