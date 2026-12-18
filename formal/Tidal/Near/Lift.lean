import Tidal.Near.Value

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

/-! Sample at an arbitrary point of a fixed box. Read physical,
unnormalized quantities by multiplying back the central expansion. -/

def eventAt (d : Chart) (u r : ℝ) := pose d.o (d.clock u) (d.angle r)

variable {ι : Type} {s : Scale ι} {X Y : s.K} {A B F : ι → ℝ}

theorem unscale (ha : Read s A X) (hx : 0 < X)
    (h : Read s (fun i => F i/A i) Y) : Read s F (Y*X) :=
  (h.mul ha).congr ((ha.nonzero hx.ne').mono fun _ hi => div_mul_cancel₀ _ hi)

theorem perturb (hb : Read s B Y) (h : Read s (fun i => F i-B i) 0) :
    Read s F Y := by simpa only [sub_add_cancel,zero_add] using! h.add hb

namespace Side
variable (σ : Side) {a : ι → Train} {j : ι → ℕ} {θ c y r : ι → ℝ} {C M : ℝ}
  {x : Core s.K}

def chart (a : Train) (j : ℕ) (c θ : ℝ) := chartAt a c (σ.center a j) θ

theorem read_tilt (p : Anchor s a j x) :
    ∃ h, Read s (fun i => σ.finalTilt (a i) (j i)) h ∧ x.P*h = σ.sign*|x.P| := by
  obtain ⟨v,hv,_⟩ := read_dir s a j
  have ht : Read s (fun _ => σ.sign) (σ.sign : s.K) := by
    cases σ
    · exact (Read.one s).neg
    exact Read.one s
  exact ⟨_,ht.mul hv,(p.P.mul (ht.mul hv)).eq (ht.mul p.P.abs) (.of_forall fun _ => by
    rw [mul_left_comm,mul_comm _ (dir _ _),(orientation _ _).2.1]; rfl)⟩

theorem sample (w : Matches s (fun i => σ.chart (a i) (j i) (c i) (θ i))
      (fun i => σ.endModel (a i) (j i)))
    (p : Anchor s a j x) (hh : Read s (fun i => (a i).o.h (σ.center (a i) (j i))) x.H)
    (hc : ∀ᶠ i in s.u, Controlled (a i) C) (hb : 0 ≤ M)
    (hy : ∀ᶠ i in s.u, y i ∈ band M) (hr : ∀ᶠ i in s.u, r i ∈ band M) :
    ∃ n D h, Sample s
      (fun i => eventAt (σ.chart (a i) (j i) (c i) (θ i)) (y i) (r i))
      n x.H D x.P h 0 ∧ x.P*h = σ.sign*|x.P| := by
  let d i := σ.chart (a i) (j i) (c i) (θ i)
  let F i := eventAt (d i) (y i) (r i)
  have ht : ∀ᶠ i in s.u, (a i).o.a ≤ (d i).clock (y i) :=
    ((w.domain M).and hy).mono fun i hi => (d i).active (hi.1 hi.2)
  obtain ⟨n,D,hn,hD⟩ := bounded_twist (s := s) hc ht
  obtain ⟨h,ha,he⟩ := σ.read_tilt p
  have hm (k : Fin 8) : Read s (fun i =>
      coords ((d i).field (y i) (r i)) k - coords (seed (σ.endModel (a i) (j i))) k) 0 := by
    apply (w.components hb hy hr k).congr
    exact .of_forall fun i => by simp only [constant (m := σ.endModel (a i) (j i)) rfl]; rfl
  have hH := unscale hh p.pos (perturb (Read.one s)
    (F := fun i => (F i).H/(d i).H) (hm 1))
  have hP := unscale hh p.pos (perturb (p.P.div p.H p.pos.ne')
    (F := fun i => (F i).P/(d i).H) (hm 3))
  have hJ := unscale hh p.pos (perturb (Read.zero s)
    (F := fun i => (F i).J/(d i).H) (hm 4))
  have hC := unscale hh p.pos (perturb (Read.zero s)
    (F := fun i => (F i).C/(d i).H) (hm 5))
  rw [one_mul] at hH
  rw [div_mul_cancel₀ _ p.pos.ne'] at hP
  rw [zero_mul] at hJ hC
  exact ⟨n,D,h,⟨ht.mono fun _ hi => pose_valid hi _,hn,hH,hD,hP,hJ,hC,
    perturb ha (hm 6),perturb (Read.zero s) (hm 7)⟩,he⟩

end Side

end
end Tidal.Zoom
