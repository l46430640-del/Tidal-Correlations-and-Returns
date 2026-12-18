import Tidal.Assembly.Online

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter
noncomputable section
open scoped ENNReal Classical

namespace Online

variable {X Y : ℝ → ℂ} {u v : ℕ → Scan.Cut} {R n w a k p : ℕ} {ε Z : ℝ}
  {P : ℕ → Strategy} {j : Fin 2}

/-- Only the length date matters. Its announcement may be as late as
n-w, even if the bit date g has already passed. -/
def Counted (f : ℕ → Option (ℕ × ℕ)) (w k n : ℕ) :=
  ∃ a, a+w ≤ n ∧ ∃ q, f a = some q ∧ n ≤ q.2+k ∧ q.2 ≤ n+k ∧ ∀ b < a, f b = none

def early (P : ℕ → Strategy) (k : ℕ) : DecideFirst := fun ε p a d F H =>
  let f (i) := P p ε i d (take i F) (take i H)
  if ∃ b ≤ a, ∃ q, f b = some q ∧ q.2 ≤ p-1+k ∧ ∀ i < b, f i = none then
    ⟨fun j => if j = 0 then 0 else 1,by intro; split <;> norm_num,by simp⟩
  else
    ⟨fun j => if j = 0 then 1 else 0,by intro; split <;> norm_num,by simp⟩

theorem Counted.early (h : Counted (run (P p) R ε Z X Y u v) w k n)
    (ho : Cluster.Across (2*k) j (a+w) p n) :
    (Online.early P k ε (a+w+1) a _ (Tape.signal R a ε Z X u)
      (Tape.signal R a ε Z Y v)).chance j = 1 := by
  obtain ⟨hp,ho⟩ := ho
  subst p
  let f (i) := P (a+w+1) ε i _ (take i (Tape.signal R a ε Z X u))
      (take i (Tape.signal R a ε Z Y v))
  have ht (i) (hi : i ≤ a) : f i = run (P (a+w+1)) R ε Z X Y u v i := by
    unfold f run
    rw [take_signal hi,take_signal hi]
  obtain ⟨b,hb,q,hq,hl,hu,hf⟩ := h
  unfold Online.early
  dsimp only
  split
  next he =>
    obtain ⟨i,hi,t,h₁,h₂,h₃⟩ := he
    have : i = b := by
      rcases lt_trichotomy i b with h|h|h
      · change f i = some t at h₁
        rw [ht i hi,hf i h] at h₁
        contradiction
      · exact h
      have hh : f b = none := h₃ b h
      rw [ht b (by omega),hq] at hh
      contradiction
    subst i
    have ht' : t = q := Option.some.inj (h₁.symm.trans ((ht b hi).trans hq))
    subst t
    split at ho
    · omega
    next hj => simp [hj]
  next hn =>
    split at ho
    next hj => simp [hj]
    exact (hn ⟨b,by omega,q,(ht b (by omega)).trans hq,by omega,
      fun i hi => (ht i (by omega)).trans (hf i hi)⟩).elim

theorem Timely.counted {f : ℕ → Option (ℕ × ℕ)} {q : ℕ × ℕ}
    (h : Timely f w q) : Counted f w 0 q.2 := by
  obtain ⟨a,ha,hq,hb⟩ := h
  exact ⟨a,ha.trans (min_le_right ..),q,hq,le_rfl,le_rfl,hb⟩

end Online

namespace Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}

/-- P can even use the exact bit date from the first round. -/
def missed (N : Assembly δ d C σ u S) (P : ℕ → Strategy) (R w k : ℕ) (c b : ℝ)
    (D : ℝ → Set ℝ) (l : ℝ) :=
  {ε ∈ D l | ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ε ∈ N.changes a ∧ N.Splits a ε ∧
      ∀ c₀ (r : Rider (Data.first d)) (t : Rider (Data.second d))
        (f : Axes (N.west a r)) (g : Axes (N.series a t ε)) i j,
        let X := ((N.model c₀ a).world ε).g
        let q := N.positions a ε
        ¬Online.Counted (Online.run (P q.1) R ε (Cluster.budget c b ε)
          (f.signal X) (g.signal X) i j) w k q.2}

def Obstruction (N : Assembly δ d C σ u S) :=
  ∀ (P : ℕ → Strategy) (R : ℕ), 1 < R → ∀ w k : ℕ, ∀ c : ℝ, c ≤ 2*((w:ℝ)+1) → ∀ b : ℝ,
    ∀ D : ℝ → Set ℝ, (∀ l ∈ S, RightFull (D l)) →
    ∀ᵐ l ∂volume.restrict S, ∀ α ∈ Ioo (0:ℝ) (1/2), ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (α*r) ≤ volume (Ioo 0 r ∩ N.missed P R w k c b D l)

theorem Distance.obstruction (h : N.Distance) : N.Obstruction := by
  intro P R hR w k c hc b D hD
  filter_upwards [h (2*k) (Online.early P k) R hR w c hc b D hD] with l hl α hα
  apply (hl α hα).mono
  intro r hr
  refine hr.trans (measure_mono (inter_subset_inter_right _ ?_))
  rintro ε ⟨hd,he,hε,hs,a,_,j,ho,hj⟩
  refine ⟨hd,he,hε,hs,?_⟩
  intro c₀ r t f g i q X p ht
  have hh := hj c₀ r t f g i q
  dsimp only at hh
  rw [ht.early ho] at hh
  norm_num at hh

end Assembly

end
end Tidal.Letter
