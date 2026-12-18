import Tidal.Sharp.Parity

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

def wing (x : Core ℝ) (r : Polar) (c : ℝ) : ℂ :=
  (x.P:ℂ)^2*Tides.phase r-2*x.H*x.P*c

def small (x : Core ℝ) (r : Polar) := wing x r x.β
def large (x : Core ℝ) (r : Polar) := wing x r x.α
def middle (x : Core ℝ) (r : Polar) := -(small x r + large x r)

def modelI (x : Core ℝ) (r : Polar) := Pencil.pair (small x r) (large x r)
def modelJ (x : Core ℝ) (r : Polar) := Pencil.prod (small x r) (large x r)

theorem model (x : Core ℝ) (r : Polar) :
    Split (modelI x r) (modelJ x r) (middle x r) (small x r) (large x r) := by
  unfold middle modelI modelJ Pencil.pair Pencil.prod
  constructor <;> ring

theorem freeze_coeff {x : Core ℝ} (hx : x.Valid) (r : Polar) :
    axis x.H x.P (Tides.phase r)^2 - block x.H x.P (Tides.phase r) = modelI x r ∧
    axis x.H x.P (Tides.phase r) * block x.H x.P (Tides.phase r) = modelJ x r := by
  have he : (x.α:ℂ)+x.β = 1 := by exact_mod_cast hx.sweep.sum
  have hq : 4*(x.H:ℂ)^2*x.α*x.β = (x.P:ℂ)^2 := by exact_mod_cast hx.sweep.equation
  have hh : axis x.H x.P (Tides.phase r) = middle x r := by
    unfold axis middle small large wing
    linear_combination -2*(x.H:ℂ)*x.P*he
  have hb : block x.H x.P (Tides.phase r) = small x r*large x r := by
    unfold block small large wing
    linear_combination 2*(x.H:ℂ)*x.P^3*Tides.phase r*he - (x.P:ℂ)^2*hq
  rw [hh,hb]
  unfold middle modelI modelJ Pencil.pair Pencil.prod
  constructor <;> ring

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ}
variable {t θ : ι → ℝ} {C : ℝ} {x : Core s.K} {n D h z : s.K}

def start (a : ι → Train) (j : ι → ℕ) (i : ι) := origin (a i) (j i)

theorem read_wing (m : Anchor s a j x)
    (M : Sample s (atPoint a t θ) n x.H D x.P h z) {f : ι → ℝ} {c : s.K}
    (hc : Read s f c) :
    CRead s (fun i => wing (start a j i) (atPoint a t θ i) (f i)) (side x.H x.P h z c) := by
  have he := ((m.P.cast.pow 2).mul M.angle).sub
    ((((CRead.ofNat s 2).mul m.H.cast).mul m.P.cast).mul hc.cast)
  rw [m.sweep.axis,← mul_sub] at he
  exact he

theorem read_models (m : Anchor s a j x) (M : Sample s (atPoint a t θ) n x.H D x.P h z) :
    CRead s (fun i => middle (start a j i) (atPoint a t θ i)) (leading x.H x.P h z x.α x.β) ∧
    CRead s (fun i => small (start a j i) (atPoint a t θ i)) (side x.H x.P h z x.β) ∧
    CRead s (fun i => large (start a j i) (atPoint a t θ i)) (side x.H x.P h z x.α) := by
  have hv := read_wing m M m.read_β
  have hw := read_wing m M m.read_α
  exact ⟨(hv.add hw).neg,hv,hw⟩

theorem coefficients (e : Epoch s a j C) (m : Anchor s a j x)
    (hw : ∀ᶠ i in s.u, Window (a i) (j i) (t i) C)
    (M : Sample s (atPoint a t θ) n x.H D x.P h z) :
    CFast s (rate s a j t) (fun i => quad (data (atPoint a t θ i)) - modelI (start a j i) (atPoint a t θ i)) ∧
    CFast s (rate s a j t) (fun i => cubic (data (atPoint a t θ i)) - modelJ (start a j i) (atPoint a t θ i)) := by
  let b := rate s a j t
  obtain ⟨hJ,hC⟩ := walls (u := t) hw (.of_forall fun _ => right_mem_uIcc)
  obtain ⟨hH,hP⟩ := frozen e hw
  have h₀ : Close s b (fun i => ((atPoint a t θ i).H : ℂ))
      (fun i => ((start a j i).H:ℂ)) (cx x.H) :=
    ⟨M.rH.cast,m.H.cast,by simpa only [Complex.ofReal_sub] using! hH.cast⟩
  have p : Close s b (fun i => ((atPoint a t θ i).P : ℂ))
      (fun i => ((start a j i).P:ℂ)) (cx x.P) :=
    ⟨M.rP.cast,m.P.cast,by simpa only [Complex.ofReal_sub] using! hP.cast⟩
  have f := Close.refl M.angle b
  have c := Close.refl (CRead.ofNat s 2) b
  have u := ((c.mul h₀).mul p).sub ((c.mul (p.pow 2)).mul f)
  have v := ((p.pow 4).mul ((Close.refl (CRead.one s) b).add (f.pow 2))).sub
    (((c.mul h₀).mul (p.pow 3)).mul f)
  obtain ⟨hi,hj⟩ := parity M (b := b) ⟨hJ,hC⟩
  constructor
  · apply (hi.add (((u.pow 2).sub v).bound)).congr
    filter_upwards [e.control] with i h'
    have hi' := (freeze_coeff (Finite.valid h' (j i)) (atPoint a t θ i)).1
    unfold axis block at hi'
    simp only [mainI,X,B,axis,block,start,hi',sub_add_sub_cancel]
  · apply (hj.add (u.mul v).bound).congr
    filter_upwards [e.control] with i h'
    have hj' := (freeze_coeff (Finite.valid h' (j i)) (atPoint a t θ i)).2
    unfold axis block at hj'
    simp only [mainJ,X,B,axis,block,start,hj',sub_add_sub_cancel]

end
end Tidal.Sharp
