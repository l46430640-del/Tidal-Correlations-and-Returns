import Tidal.Returns.Intensity

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Paths
variable {γ : Route} {R : ℝ → ℝ} {J D : Set ℝ}

open Passage Shadow
variable {w : Train} {i : ℕ} {d q δ j k : ℝ} {ψ : ℝ → ℝ}

open Tidal.Frame Panorama
variable {v m : ℝ}

open Zoom (Side)
variable {l : ℕ → ℕ} {σ : Side}

def Along (s : Model) (r : Reference) (w : Train) (l : ℕ → ℕ) (q : ℝ) :=
  (∀ σ, Approaches s r w l σ (kasnerStrength σ q)) ∧
  ∀ δ > 0, ∀ X : ℕ → ℝ, (∀ᶠ n in atTop, δ ≤ |sin (r.angle (X n))|) →
    let f n := Zoom.pivot w (l n) (r.angle (X n))
    let p n := r.site (f n) (X n)
    (∀ᶠ n in atTop, crest s (p n).1 (X n) ∧ Dominant s (p n)) ∧
    Tendsto (fun n => Replica.normalized s (p n)) atTop (𝓝 (3/(4*skew q^3))) ∧
    Tendsto (fun n => Optics.balance (s.physical (p n))) atTop (𝓝 (Passage.magnetic q))

theorem sequence (h : Represents r s.g) (hw : w.o = r.o) (hq : 1 ≤ q)
    (hl : Tendsto l atTop atTop) (hu : Tendsto (fun n => Q w (l n)) atTop (𝓝 q)) :
    Along s r w l q := by
  refine ⟨center_limit h hw hl hu,?_⟩
  intro δ hd X hx f p
  have hp : ∀ᶠ n in atTop, Peak w (l n) (f n) (r.angle (X n)) :=
    ((hl.eventually (uniformly w hd)).and hx).mono fun _ hn => hn.1 _ hn.2
  have ha := (later hl (hp.mono fun _ hn => hn.arc)).eventually (eventually_gt_atTop r.o.a)
  refine ⟨?_,(invariant_limit hl hq hu hp).congr' ?_,(balance_limit hl hq hu hp).congr' ?_⟩
  · filter_upwards [hp,ha] with n hn ht
    have hv := top h hw ht hn
    exact ⟨hv.1,hv.2.1⟩
  · filter_upwards [hp,ha] with n hn ht
    have hv := hn.tilt_zero
    rw [hw] at hv ⊢
    exact ((copy h ht.le (X n)).normalized hv).symm
  filter_upwards [ha] with n ht
  rw [hw]
  exact (copy h ht.le (X n)).normal_ratio.symm

/-- One sequence works for every closed nonpolar arc. The two centers
and the intervening peak may be sampled at unrelated positions. -/
theorem alternative (h : Represents r s.g) (hw : w.o = r.o) :
    Along s r w id phi ∨
    ∃ q ∈ Icc 1 (√2), ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧ Along s r w l q := by
  rcases Passage.split w with hu|⟨q,hq,l,hl,hu⟩
  · exact .inl (sequence h hw high_phi.le tendsto_id hu)
  exact .inr ⟨q,hq,l,hl,sequence h hw hq.1 hl hu⟩

end
end Tidal.Returns
