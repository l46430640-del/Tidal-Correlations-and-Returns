import Tidal.Pulse.Change

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! The same impulse bounds the change up to *any* time of
the excursion. No localization of the twist bounce is needed. -/

def flowI (o : Orbit) (d x : ℝ) := transported (o.h x) (d*o.p x) (o.j x) (o.n x)
def flowG (o : Orbit) (d x : ℝ) := o.h x-d*o.p x/2

variable {a : Train} {i : ℕ} {t u C : ℝ}

theorem reflect_at (o : Orbit) (ht : o.a ≤ t) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    RadialAt o.R (fun x => d*o.s x) (fun x => d*o.p x) o.n o.φ t := by
  rcases hd with rfl|rfl
  · simpa using o.flow t ht
  simpa using! reflect (o.flow t ht)

theorem transported_at (ht : t ∈ leg a i) :
    let o := a.o
    let d := dir a i
    let s := fun x => d*o.s x
    StateAt (fun x => d*o.p x) (upper o.R s) (Turn.lower o.R s) o.n (fun x => √(o.φ x)) (flowG o d) t := by
  have hs : 0 ≤ dir a i*a.o.s t := (along ht).symm ▸ abs_nonneg _
  have he := radial_state (reflect_at a.o ((a.starts i).trans ht.1) (orientation a i).1) hs
  dsimp only
  have hh : H a.o.R (fun x => dir a i*a.o.s x) (fun x => dir a i*a.o.p x) a.o.n a.o.φ = a.o.h := by
    funext x
    rcases (orientation a i).1 with hd|hd <;> simp [hd,H,Orbit.h]
  rw [hh] at he
  exact he

theorem wall_sq (o : Orbit) {d : ℝ} (hd : d = 1 ∨ d = -1) (x : ℝ) :
    let s := fun t => d*o.s t
    (upper o.R s x - Turn.lower o.R s x)^2 = o.j x^2 := by
  have he (v : ℝ → ℝ) : upper o.R v x-Turn.lower o.R v x = o.R x*sinh (v x) := by
    unfold upper Turn.lower
    rw [sinh_eq]
    ring
  rcases hd with rfl|rfl <;> simp [he,Orbit.j]

theorem scalar_eq (o : Orbit) {d : ℝ} (hd : d = 1 ∨ d = -1) (x : ℝ) :
    let s := fun t => d*o.s t
    invariant (fun t => d*o.p t) (upper o.R s) (Turn.lower o.R s) o.n (flowG o d) x =
      flowI o d x := by
  simp only [invariant,energy,wall_sq o hd,flowG,flowI,transported]
  ring

theorem carry (ht : t ∈ leg a i) :
    let d := dir a i
    let g := flowG a.o d
    let V := flowI a.o d
    let z := a.z i
    0 ≤ g t-g z ∧ g t-g z ≤ a.H (i+1)-a.H i+(a.v i+a.v (i+1))/2 ∧
    |√(V t)-√(V z)| ≤ 3*√(2*g z)*(g t-g z) := by
  have hm : MonotoneOn (flowG a.o (dir a i)) (leg a i) :=
    increasing fun _ hx => ⟨_,(transported_at hx).hg,(transported_at hx).gpos⟩
  have hl : a.z i ∈ leg a i := left_mem_Icc.mpr (a.chain i).ordered.le
  have hu : a.z (i+1) ∈ leg a i := right_mem_Icc.mpr (a.chain i).ordered.le
  refine ⟨sub_nonneg.mpr (hm hl ht ht.1),?_,?_⟩
  · have he := hm ht hu ht.2
    simp only [flowG,(orientation a i).2.1,(orientation a i).2.2,Train.H] at he ⊢
    linarith only [he]
  have h := scalar_change ht.1 (fun x hx => transported_at
    (show x ∈ leg a i from ⟨hx.1,hx.2.trans ht.2⟩)) (by
      intro x hx
      simp only [energy,wall_sq _ (orientation a i).1,mul_pow]
      have hp := a.o.amp_pos ((a.starts i).trans hx.1)
      have hh : 0 < a.o.p x^2+a.o.j x^2 := (div_pos_iff_of_pos_right
        (sq_pos_of_pos (a.o.rpos ((a.starts i).trans hx.1)))).mp hp
      rcases (orientation a i).1 with hd|hd <;> simpa [hd] using hh)
  rw [scalar_eq _ (orientation a i).1,scalar_eq _ (orientation a i).1] at h
  exact h

theorem flowI_nonneg (ht : t ∈ leg a i) : 0 ≤ flowI a.o (dir a i) t := by
  have hm := Turn.identity (transported_at ht)
  rw [scalar_eq a.o (orientation a i).1] at hm
  apply nonneg_of_mul_nonneg_right _ (mul_pos two_pos (a.o.npos ((a.starts i).trans ht.1)))
  rw [hm]
  unfold energy
  positivity

theorem carry_bound (h : a.Late C (3/2)) (ht : t ∈ leg a i) :
    let d := dir a i
    let g := flowG a.o d
    let V := flowI a.o d
    let z := a.z i
    |g t-g z| ≤ a.B (3/2) i ∧
    |√(V t)-√(V z)| ≤ 6*a.B (3/2) i := by
  obtain ⟨h0,h1,h2⟩ := carry ht
  have he := (h.weights i).2
  rw [div_le_iff₀ ((a.vpos i).trans (a.vlt i))] at he
  have hb := Train.Bpos (a := a) (3/2) i
  have hh := h.h_le i
  have hg := mul_le_of_le_one_right hb.le hh
  have hs : flowG a.o (dir a i) t-flowG a.o (dir a i) (a.z i) ≤ a.B (3/2) i := by
    linarith only [he,hg,hb,h1]
  refine ⟨(abs_of_nonneg h0).le.trans hs,h2.trans ?_⟩
  have hu : √(2*flowG a.o (dir a i) (a.z i)) ≤ 2 := by
    rw [flowG,(orientation a i).2.1]
    exact sqrt_le_iff.mpr ⟨by norm_num,by change 2*(a.H i-a.v i/2) ≤ _; linarith [a.vpos i]⟩
  linarith only [hs,mul_le_mul_of_nonneg_right hu h0]

end
end Tidal.Pulse
