import Tidal.Spectrum.Labels

open Set Filter Topology Real
namespace Tidal.Spectral
noncomputable section
open Turn Tidal.Frame Residue Tides
open scoped Classical

/-! Three eigenvalues of the affine pencil and three eigenvalues
in units of the expansion. The latter are exactly the three
curves in the Letter, up to a negligible remainder. -/

open Pencil

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def side (H P h z a : R) := (2*cx H*cx P)*(point H P h z-cx a)

theorem scaled_point {H P q k a b : R} (e : Sweep H P q k a b) (h z : R) :
    unit h z * (2*cx H*cx P) = 4*(cx H)^2 * point H P h z := by
  have hp : cx P ≠ 0 := (map_ne_zero _).mpr e.nz
  apply mul_right_cancel₀ hp
  linear_combination 2*cx H*e.axis h z

theorem shape {H P q k a b : R} (e : Sweep H P q k a b) (h z t : R) :
    unit h z/4*side H P h z t/(cx H)^2 = point H P h z*(point H P h z-cx t) := by
  have hh : cx H ≠ 0 := (map_ne_zero _).mpr e.pos.ne'
  field_simp
  unfold side
  linear_combination (point H P h z-cx t)*scaled_point e h z

def Spectrum (M : Mat) (x y z : ℂ) := ∀ t, Eigen M t ↔ t = x ∨ t = y ∨ t = z

variable {r : Polar} {u v w : ℂ} {ℓ : ℝ}

theorem affine (h : Split (quad (data r)) (cubic (data r)) u v w) :
    Spectrum (A r) u v w :=
  fun t => (eigen_A r t).trans h.roots

theorem full (hr : r.valid) (hl : 0 < ℓ)
    (h : Split (quad (data r)) (cubic (data r)) u v w) :
    Spectrum (physical r ℓ) (factor r ℓ*u) (factor r ℓ*v) (factor r ℓ*w) := by
  rw [physical_eq hr]
  change Spectrum (factor r ℓ • A r) _ _ _
  have hf := factor_ne hr hl
  intro t
  obtain ⟨z,rfl⟩ : ∃ z, t = factor r ℓ*z := ⟨_,(mul_div_cancel₀ t hf).symm⟩
  rw [scaled hf,affine h,mul_right_inj' hf,mul_right_inj' hf,mul_right_inj' hf]

def relative (ℓ H : ℝ) (z : ℂ) : ℂ := z*ℓ^2/(H:ℂ)^2

theorem relative_eq (r : Polar) (hℓ : 0 < ℓ) (H : ℝ) (u : ℂ) :
    relative ℓ H (factor r ℓ*u) = phase r/4*u/(H:ℂ)^2 := by
  have h : (ℓ:ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  unfold relative factor
  congr 1
  field_simp

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H D P h z q k a b : s.K}

def Decomposition (r : ι → Polar) (u v w : ι → ℂ) :=
  ∀ i, Split (quad (data (r i))) (cubic (data (r i))) (u i) (v i) (w i)

theorem modes (m : Sample s r n H D P h z) (e : Sweep H P q k a b) :
    ∃ u v w, Decomposition r u v w ∧
      CRead s u (-(side H P h z b+side H P h z a)) ∧
      CRead s v (side H P h z b) ∧ CRead s w (side H P h z a) := by
  obtain ⟨hi,hj,_⟩ := m.tide e (v := fun _ => 0) (.of_forall fun _ => by norm_num)
  obtain ⟨v,w,u,hu,hv,hw,he⟩ := lift_split hi hj
  exact ⟨u,v,w,fun i => (hu i).cycle.cycle,he,hv,hw⟩

theorem curves (m : Sample s r n H D P h z) (e : Sweep H P q k a b)
    {b₀ H₀ : ι → ℝ} (hb : ∀ᶠ i in s.u, 0 < b₀ i) (hH : Read s H₀ H) :
    let X := point H P h z
    ∃ f g u : ι → ℂ, (∀ᶠ i in s.u, Spectrum (physical (r i) (b₀ i)) (f i) (g i) (u i)) ∧
      CRead s (fun i => relative (b₀ i) (H₀ i) (f i)) (X*(1-2*X)) ∧
      CRead s (fun i => relative (b₀ i) (H₀ i) (g i)) (X*(X-cx b)) ∧
      CRead s (fun i => relative (b₀ i) (H₀ i) (u i)) (X*(X-cx a)) := by
  obtain ⟨f,g,u,he,hf,hg,hu⟩ := modes m e
  let L (v : ι → ℂ) (i : ι) := factor (r i) (b₀ i)*v i
  have h₀ : cx H ≠ 0 := (map_ne_zero _).mpr e.pos.ne'
  have rd {v : ι → ℂ} {t : Z s.K} (hv : CRead s v t) :
      CRead s (fun i => relative (b₀ i) (H₀ i) (L v i)) (unit h z/4*t/(cx H)^2) := by
    refine ((((m.angle.div (CRead.ofNat s 4) (by norm_num)).mul hv).div
      (hH.cast.pow 2) (pow_ne_zero _ h₀))).congr (hb.mono fun i hi => (relative_eq _ hi _ _).symm)
  refine ⟨L f,L g,L u,?_,?_,by rw [← shape e]; exact rd hg,by rw [← shape e]; exact rd hu⟩
  · filter_upwards [hb,m.valid] with i hi hr using full hr hi (he i)
  have ha : cx a+cx b = 1 := by rw [← map_add,e.sum,map_one]
  have h' := rd hf
  rw [mul_neg,mul_add,neg_div,add_div,shape e,shape e] at h'
  convert h' using 1
  linear_combination -point H P h z*ha

end
end Tidal.Spectral
