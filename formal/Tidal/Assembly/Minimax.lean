import Tidal.Assembly.Transcript

open Set Filter Topology Real
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover

variable {δ d C σ B η b ε L : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ} {i k R : ℕ} {l n : S}

/-- Incorporate the measurement bounds in any proposed restriction
of right density one, before choosing the rival experiments. -/
theorem Aligned.test_steps (h : N.Aligned w) (hc : N.Precision)
    {E : Set ℝ} (he : E ⊆ S) {D : ℝ → Set ℝ} (hd : ∀ l ∈ E, RightFull (D l))
    (B : ℝ) (hη : 0 < η) :
    ∃ V : ℝ → Set ℝ, (∀ l ∈ E, RightFull (V l)) ∧ ∀ (l : S) ε, ε ∈ V l →
      ε ∈ D l ∧ ε ∈ N.changes l ∧ Rival.Trial (u 0) C (Data.margin d) B η σ ε
        (Selection.record u l) (Selection.record u (N.rate l ε)) := by
  classical
  let U (l : S) := {ε ∈ N.changes l | Rival.Trial (u 0) C (Data.margin d) B η σ ε
    (Selection.record u l) (Selection.record u (N.rate l ε))}
  let V (l : ℝ) := if hl : l ∈ S then D l ∩ U ⟨l,hl⟩ else ∅
  have hV (l) (hl : l ∈ E) : RightFull (V l) := by
    let a : S := ⟨l,he hl⟩
    rw [show V l = D l ∩ U a by simp [V,a,he hl]]
    exact Streak.full_inter (hd l hl) (Rival.cut (h.full a).2.2 (h.trials hc a B hη))
  refine ⟨V,hV,?_⟩
  intro l ε hε
  rwa [show V l = D l ∩ U l by simp [V,l.property]] at hε

structure Rivals (N : Assembly δ d C σ u S) (R : ℕ) (B η b L : ℝ)
    (l n : S) (ε : ℝ) (i k : ℕ) : Prop where
  close : |l.val-n.val| ≤ L*ε
  steps : ε ∈ N.changes l ∩ N.changes n
  first : N.Splits l ε ∧ N.Splits n ε
  visible : N.SameInput R l ε b (Selection.record u l) i ∧
    N.SameInput R n ε b (Selection.record u l) i
  collision : Rival.Collision R (u 0) C (Data.margin d) B η b ε
    (Selection.record u l) (Selection.record u (N.rate l ε))
    (Selection.record u n) (Selection.record u (N.rate n ε)) i k

/-- No common output from the amplitude and the entire transcript
is within k of both answers, for either index. -/
theorem Rivals.miss (h : N.Rivals R B η b L l n ε i (2*k)) (a j : ℕ) :
    (k < ((a : ℤ)-(N.positions l ε).1).natAbs ∨ k < ((a : ℤ)-(N.positions n ε).1).natAbs) ∧
    (k < ((j : ℤ)-(N.positions l ε).2).natAbs ∨ k < ((j : ℤ)-(N.positions n ε).2).natAbs) := by
  have hf : Far (N.positions l ε) (N.positions n ε) (2*k) := by
    right
    dsimp only [positions]
    rw [h.collision.early.1,h.collision.early.2]
    exact ⟨h.collision.apart.1,by have := h.collision.apart.2; omega⟩
  exact hf.miss _ _

/-- The two rival trials survive arbitrary positive-measure restrictions
on the base and even separately chosen full right-density restrictions
on the amplitudes. The base separation is of order at most ε. -/
def Minimax (N : Assembly δ d C σ u S) :=
  ∀ k : ℕ, ∃ L > 0, ∀ E ⊆ S, 0 < volume E → ∀ D : ℝ → Set ℝ,
    (∀ l ∈ E, RightFull (D l)) → ∀ B, ∀ η > 0, ∀ b : ℝ,
    ∀ R : ℕ, 1 < R → ∀ v > 0,
    ∃ l : S, l.val ∈ E ∧ ∃ n : S, n.val ∈ E ∧
      ∃ ε ∈ D l ∩ D n, ε ∈ Ioo (0:ℝ) v ∧ ∃ i, N.Rivals R B η b L l n ε i k

theorem Aligned.minimax (h : N.Aligned w) (hc : N.Precision)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) : N.Minimax := by
  classical
  intro k
  obtain ⟨r,hr,c,ht⟩ := Rival.interior k
  refine ⟨2/r,div_pos two_pos hr.1,?_⟩
  intro E he hp D hd B η hη b R hR v hv
  obtain ⟨V,hV,ht'⟩ := h.test_steps hc he hd B hη
  obtain ⟨l,hl,n,hn,ε,hε,hv',i,hi⟩ := Rival.pair (Watch.restrict hf.fiber hs hm)
    he hp hV hc.chart.1 hr ht hR b hv
  let a : S := ⟨l,he hl⟩
  let t : S := ⟨n,he hn⟩
  obtain ⟨h₁,he₁,hx⟩ := ht' a _ hε.1
  obtain ⟨h₂,he₂,hz⟩ := ht' t _ hε.2
  have hj := hi.collision hc.chart.1 hr ht hx hz
  have hh := (hc.chart.bounds t.2 a.2).1.trans
    (hi.close hx.left.typical.1 hz.left.typical.1 hr.1)
  exact ⟨a,hl,t,hn,ε,⟨h₁,h₂⟩,hv',i,by linarith only [hh,abs_nonneg (l-n)],
    ⟨he₁,he₂⟩,⟨h.splits he₁ hx.bits hx.counts,h.splits he₂ hz.bits hz.counts⟩,
    ⟨h.transcript he₁ hj hx.left (by simp) (by simp),
     h.transcript he₂ hj hx.left (by simp [t]) (by simp)⟩,hj⟩

end
end Tidal.Letter.Assembly
