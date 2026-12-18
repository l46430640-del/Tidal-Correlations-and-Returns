import Tidal.Spectrum.Gaps
import Tidal.Location.Calibration

open Set Filter Topology Real
namespace Tidal.Spectral
noncomputable section
open Turn Tidal.Frame Residue Tides Pulse Shadow
open scoped Classical

/-! Uniform exponential matching of the three eigenvalue curves
on the entire central window, with no angular restriction. -/

def Tip (x : Core ℝ) (r : Polar) : ℂ := ((x.P/(2*x.H):ℝ):ℂ)*Tides.phase r
def arcX (t : ℂ) := t*(1-2*t)
def arcY (x : Core ℝ) (t : ℂ) := t*(t-x.β)
def arcB (x : Core ℝ) (t : ℂ) := t*(t-x.α)

def Fits (x : Core ℝ) (r : Polar) (ℓ ε : ℝ) :=
  ∃ f g u, Spectrum (physical r ℓ) f g u ∧
    ‖relative ℓ x.H f - arcX (Tip x r)‖ +
    ‖relative ℓ x.H g - arcY x (Tip x r)‖ +
    ‖relative ℓ x.H u - arcB x (Tip x r)‖ ≤ ε

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n D h z : s.K}
  {a : ι → Train} {j : ι → ℕ} {x : Core s.K} {ℓ : ι → ℝ}

theorem read_tip (p : Anchor s a j x) (m : Sample s r n x.H D x.P h z) :
    CRead s (fun i => Tip (origin (a i) (j i)) (r i)) (point x.H x.P h z) := by
  have he : point x.H x.P h z = cx (x.P/(2*x.H))*unit h z := by
    have := p.pos
    apply QuadraticAlgebra.ext <;> simp [point,unit] <;> field_simp
  rw [he]
  exact (p.P.div ((Read.two s).mul p.H) (mul_pos two_pos p.pos).ne').cast.mul m.angle

theorem match_curves (p : Anchor s a j x) (m : Sample s r n x.H D x.P h z)
    (hb : ∀ᶠ i in s.u, 0 < ℓ i) :
    ∃ f, Read s f 0 ∧ ∀ᶠ i in s.u,
      0 ≤ f i ∧ Fits (origin (a i) (j i)) (r i) (ℓ i) (f i) := by
  obtain ⟨f,g,u,he,hf,hg,hu⟩ := curves m p.sweep hb p.H
  have ht := read_tip p m
  have hx := hf.close (ht.mul ((CRead.one s).sub ((CRead.ofNat s 2).mul ht)))
  have hy := hg.close (ht.mul (ht.sub p.read_β.cast))
  have hz := hu.close (ht.mul (ht.sub p.read_α.cast))
  have hd := (hx.add hy).add hz
  rw [zero_add,zero_add] at hd
  refine ⟨_,hd,?_⟩
  filter_upwards [he] with i hi
  exact ⟨by positivity,f i,g i,u i,hi,le_rfl⟩

theorem tolerance {l : Filter ι} {t : ι → ℝ} {P : ι → ℝ → Prop}
    (ht : Tendsto t l atTop) (hm : ∀ i, Monotone (P i))
    (h : ∀ u : Ultrafilter ι, ∀ hu : ↑u ≤ l, ∃ f, Read ⟨u,t,ht.mono_left hu⟩ f 0 ∧
      ∀ᶠ i in u, 0 ≤ f i ∧ P i (f i)) :
    ∃ c > (0:ℝ), ∀ᶠ i in l, P i (exp (-(c*t i))) := by
  let S (i : ι) := {d | 0 ≤ d ∧ P i d}
  have hb (i) : BddBelow (S i) := ⟨0,fun _ hd => hd.1⟩
  have hn : ∀ᶠ i in l, (S i).Nonempty := by
    apply ultra
    intro u hu
    obtain ⟨f,_,hf⟩ := h u hu
    exact hf.mono fun i hi => ⟨f i,hi⟩
  obtain ⟨c,hc,he⟩ := uniform (f := fun i => sInf (S i)) ht (by
    intro u hu
    obtain ⟨f,hf,ha⟩ := h u hu
    apply squeezed hf
    filter_upwards [ha] with i hi
    rw [abs_of_nonneg (le_csInf (show (S i).Nonempty from ⟨f i,hi⟩)
      (show ∀ d ∈ S i, 0 ≤ d from fun _ h => h.1))]
    exact csInf_le (hb i) hi)
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hn,he,ht.eventually (eventually_gt_atTop 0)] with i hi hh hp
  have hh' : sInf (S i) < exp (-(c/2*t i)) := by
    exact ((le_abs_self _).trans hh).trans_lt (exp_lt_exp.mpr (by nlinarith))
  obtain ⟨d,hd,hd'⟩ := exists_lt_of_csInf_lt hi hh'
  exact hm i hd'.le hd.2

structure Spot (C : ℝ) where
  a : Train
  j : ℕ
  t : ℝ
  θ : ℝ
  window : Window a j t C

def Spot.fits {C : ℝ} (w : Spot C) (ε : ℝ) :=
  Fits (origin w.a w.j) (pose w.a.o w.t w.θ) (lapse w.a.o w.t w.θ) ε

theorem eigenvalues (C : ℝ) :
    ∃ c > 0, ∃ A, ∀ (a : Train) (j : ℕ) (t θ : ℝ), A ≤ a.T j → Window a j t C →
      Fits (origin a j) (pose a.o t θ) (lapse a.o t θ) (exp (-(c*a.T j))) := by
  have hm (w : Spot C) : Monotone w.fits := by
    rintro ε η he ⟨f,g,u,h,hl⟩
    exact ⟨f,g,u,h,hl.trans he⟩
  let T : Spot C → ℝ := current Spot.a Spot.j
  have ht : Tendsto T (comap T atTop) atTop := tendsto_comap
  obtain ⟨c,hc,S,hS,h⟩ := tolerance ht hm (by
    intro u hu
    let s := onScale (ht.mono_left hu)
    obtain ⟨_,hT,_⟩ := Read.top s
    have ep : Epoch s Spot.a Spot.j C :=
      ⟨.of_forall fun w => w.window.toControlled,.of_forall fun _ => le_rfl,_,hT⟩
    obtain ⟨x,p⟩ := ep.base
    obtain ⟨_,_,_,_,_,m⟩ := central_window ep p (.of_forall Spot.window) Spot.θ
    exact match_curves p m (.of_forall fun w => lapse_pos (active w.window.arc) w.θ))
  obtain ⟨A,hA⟩ := mem_atTop_sets.mp hS
  exact ⟨c,hc,A,fun a j t θ ha hw => h (a := ⟨a,j,t,θ,hw⟩) (hA _ ha)⟩

end
end Tidal.Spectral
