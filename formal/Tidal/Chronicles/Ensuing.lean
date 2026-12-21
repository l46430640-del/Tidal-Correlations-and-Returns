import Tidal.Chronicles.Enumeration

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

def completion (o : Orbit) (γ : ℝ → ℝ) := {t | finish (pose o t (γ t))}

def interval (o : Orbit) (γ : ℝ → ℝ) (u v : ℝ) :=
  u < v ∧ v ∈ completion o γ ∧ ∀ t ∈ Ico u v, t ∉ completion o γ

def time (a : Train) (γ : ℝ → ℝ) (J : ℕ → ℕ) (d : ℝ) (b : Bool) :=
  dates (hit a (shift d γ) b) J d

namespace Origin
variable (e : Origin o C d a x J) (p : Path o γ δ)
include e p

theorem ensuing :
    ∀ᶠ k in atTop, interval o γ (time a γ J d false k) (time a γ J d true k) ∧
      time a γ J d true k < time a γ J d false (k+1) := by
  let θ := shift d γ
  have hp : Path a.o θ δ := journey e.later p
  have hx := (spans hp e.control).and (Transits.order e.control hp)
  filter_upwards [e.chain.increasing.tendsto_atTop.eventually hx] with k he
  obtain ⟨hs,ho⟩ := he
  have hr := e.chain.right k
  have hv := hs.positive hr
  have hf := (hs.interior (b := true) ⟨hs.late,fun _ => hr⟩).2
  have hw : crest a (J k) ≤ hit a θ false (J (k+1)) :=
    arc_order (e.chain.increasing (Nat.lt_succ_self k)) (right_mem_Icc.mpr (hv.1.1.trans hv.1.2))
      (inside ..)
  have hfinish (u : ℝ) (hu : u ∈ arc a (J k)) :
      u+d ∈ completion o γ ↔ u = hit a θ true (J k) := by
    have he' := (ho u hu).trans (and_iff_right hr)
    have hz : 0 ≤ u := e.later.start.ge.trans (active hu)
    change finish (pose a.o u (γ (u+d))) ↔ _ at he'
    rwa [e.later.pose hz] at he'
  refine ⟨⟨add_lt_add_left (hs.earlier hs.negative hv) d,(hfinish _ hv.1).mpr rfl,?_⟩,
    add_lt_add_left (hf.trans_le hw) d⟩
  rintro t ⟨ht,ht'⟩ hf'
  change hit a θ false (J k)+d ≤ t at ht
  change t < hit a θ true (J k)+d at ht'
  have ht'' : t-d ∈ Transits.strip a θ (J k) := ⟨by linarith,by linarith⟩
  have ht₁ := (hfinish _ (holds ht'')).mp (by rwa [sub_add_cancel])
  linarith

theorem delay (hv : ∀ᶠ t in atTop, (V t).unit) (m : ℕ) {L : ℕ → ℝ}
    (hl : ∀ n, L n ∈ Icc (time a γ J d false (m+n)) (time a γ J d true (m+n))) :
    Gauss (fun n => Device.curvature.value o γ V (L n)-1) := by
  let U := fun k => L (k-m)-d
  have hu (n : ℕ) : U (m+n) = L n-d := by simp [U]
  have ht (n : ℕ) : U (m+n) ∈ Transits.strip a (shift d γ) (J (m+n)) := by
    rw [hu]
    exact ⟨(le_sub_iff_add_le.mpr (hl n).1),(sub_le_iff_le_add.mpr (hl n).2)⟩
  have hh : ∀ᶠ s in atTop, (shift d V s).unit :=
    (tendsto_atTop_add_const_right atTop d tendsto_id).eventually hv
  have hs : ∀ᶠ k in atTop, U k ∈ Transits.strip a (shift d γ) (J k) := by
    filter_upwards [eventually_ge_atTop m] with k hk
    exact Nat.add_sub_of_le hk ▸ ht (k-m)
  have hb := drop (optional_blocks e.chain e.control e.typical (journey e.later p) hh hs) m
  have he (n : ℕ) : entries a (shift d γ) (shift d V) U (m+n) =
      Device.curvature.value o γ V (L n)-1 := by
    have hp : 0 ≤ U (m+n) := e.later.start.ge.trans (active (holds (ht n)))
    change Device.curvature.value a.o (shift d γ) (shift d V) (U (m+n))-1 = _
    rw [Device.translate e.later hp,hu,sub_add_cancel]
  simpa only [he] using hb

end Origin

end
end Tidal.Chronicles
