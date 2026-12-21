import Tidal.MotionPeak.Calibration

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

open Tides
variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C δ B : ℝ}
    {t θ v d : ι → ℝ} {r : ι → Polar} {x : Core s.K} {n H D P L h z b u w : s.K}

open Sharp Summits
variable {k f g l l₀ m m₀ q q₀ : ι → ℝ} {X Y Z : s.K}

def decode (o : Orbit) (t θ : ℝ) := Summits.decode false o t θ

theorem identities {o : Orbit} {t θ : ℝ} (hp : 0 < scalar o t θ) :
    1 < decode o t θ ∧ Passage.scalar (decode o t θ) = scalar o t θ ∧
    (Rigidity.scalar o (t,θ)).im ≠ 0 := by
  let r := Summits.scalar o t θ
  have hr : 1 < r := (Panorama.invariant hp).1
  have hs := Panorama.normalized hr
  have hq := (Panorama.shape hr).ordered
  refine ⟨hq,?_,fun he => ?_⟩
  · change Passage.scalar (Panorama.parameter r) = _
    refine Eq.trans ?_ (Panorama.invariant hp).2
    change _ = Passage.mix r
    have hv := zero_lt_one.trans hq
    have hu := zero_lt_one.trans hr
    rw [Passage.scalar,Passage.mix,hs]
    field_simp at hs ⊢
    linarith only [congrArg (·^2) hs]
  simp [scalar,Passage.quotient,he] at hp

theorem read (e : Epoch s a j C) (p : Anchor s a j x)
    (hp : ∀ᶠ i in s.u, Summit (a i) (j i) C (t i) (θ i) (v i)) :
    let A := fun i => scalar (a i).o (t i) (θ i)
    let F := fun i => decode (a i).o (t i) (θ i)
    let K := Sharp.rate s a j t/2
    let Q := fun i => Shadow.q (a i).r (j i)
    (∀ᶠ i in s.u, 0 < A i) ∧ Fast s K (fun i => F i-Q i) ∧
      Fast s K (fun i => A i-Passage.scalar (Q i)) := by
  obtain ⟨hA,hF⟩ := comparison e p hp
  have hr : ∀ᶠ i in s.u, 1 < Summits.scalar (a i).o (t i) (θ i) :=
    hA.mono fun _ h => (Panorama.invariant h).1
  have hq := zero_lt_one.trans p.sweep.ordered
  have eq : Near s (Sharp.rate s a j t) (fun i => Passage.Q (a i) (j i))
      (fun i => Shadow.q (a i).r (j i)) x.q :=
    ⟨p.read_q,p.shadow e,Sharp.reciprocal e p t⟩
  have Q := soften eq
  refine ⟨hA,?_,?_⟩
  · have hf := from_mix (b := Sharp.rate s a j t/2) hr
      (show ∀ᶠ i in s.u, 1 < Passage.ratio (a i) (j i) from .of_forall fun _ => Passage.one ..)
    have hi := invert p hr (hf (hF.congr (hA.mono fun i hi => by
      dsimp only
      rw [Passage.scalar_eq]
      exact congrArg (·-_) (Panorama.invariant hi).2.symm)))
    apply (hi.add Q.error).congr
    exact .of_forall fun i => sub_add_sub_cancel _ _ _
  have inv := (Near.fixed _ (Read.one s)).div Q hq.ne'
  have M := (Q.sub inv).sq.div ((Near.fixed _ (Read.ofNat s 3)).mul (Q.add inv)) (by positivity)
  apply (hF.add M.error).congr
  exact .of_forall fun i => sub_add_sub_cancel _ _ _

end
end Tidal.MotionPeak
