import Tidal.Semicircle.Tensors

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

open Shadow Pulse
variable {w : Train} {i j : ℕ}

open Tidal.Frame Tides Expansion
variable {r : Polar} {p : Fin 8 → ℝ}

variable {w' : Coordinates} {h z N : ℝ}
open Matrix

/-- The first axis and its orthogonal complement define two blocks.
Only terms odd in (J,W) can connect them. -/
def block (m n : Fin 3) : Prop := m = 0 ↔ n = 0

theorem correction {j w z : ℂ} (hz : ‖z‖ = 1) (hj : ‖j‖ ≤ 2*η) (hw : ‖w‖ ≤ 2*η) :
    ‖z/4*(-2*w*j+j^2*z)‖ ≤ 4*η^2 ∧
    ‖z/4*(2*w*j-2*j^2*z)‖ ≤ 4*η^2 ∧ ‖z/4*(j^2*z)‖ ≤ 4*η^2 := by
  have hm := mul_le_mul hw hj (norm_nonneg _) ((norm_nonneg _).trans hw)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hj 2
  have ha := norm_add_le (-2*w*j) (j^2*z)
  have hb := norm_sub_le (2*w*j) (2*j^2*z)
  simp only [norm_mul,norm_div,norm_neg,norm_pow,hz,Complex.norm_ofNat] at ha hb ⊢
  exact ⟨by linarith only [ha,hm,hh,sq_nonneg η],by linarith only [hb,hm,hh],
    by linarith only [hh,sq_nonneg η]⟩

theorem quadratic (hp : ‖Tides.phase (entries p)‖ = 1)
    (hj : |p 4| ≤ 2*η) (hw : |p 5| ≤ 2*η) (m n : Fin 3) (hb : block m n) :
    ‖light p m n-light (flat p) m n‖ ≤ 4*η^2 ∧
      expansion (entries p) m n = expansion (entries (flat p)) m n := by
  have hi := correction (w := ↑(p 5)) (j := ↑(p 4)) hp
    (by simpa using hj) (by simpa using hw)
  let z := Tides.phase (entries p)
  let j : ℂ := p 4
  let W : ℂ := p 5
  let r : Fin 3 → ℂ := ![z/4*(-2*W*j+j^2*z),z/4*(2*W*j-2*j^2*z),z/4*(j^2*z)]
  have hr (k : Fin 3) : ‖r k‖ ≤ 4*η^2 := by
    fin_cases k
    · exact hi.1
    · exact hi.2.1
    · exact hi.2.2
  have he : light p m n-light (flat p) m n = Matrix.diagonal r m n := by
    fin_cases m <;> fin_cases n <;> simp [block] at hb
    all_goals simp [Matrix.diagonal,light,entries,flat,A,data,pencil,Tides.phase,Sym.entry,r,z,W,j] <;> ring
  rw [he]
  constructor
  · by_cases h : m = n
    · subst n
      simpa using hr m
    simp [Matrix.diagonal,h]
    positivity
  fin_cases m <;> fin_cases n <;> simp [block] at hb
  all_goals rfl

open scoped Classical

def error (η : ℝ) (m n : Fin 3) : ℝ := if block m n then η^2 else η

theorem both :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (w : Train) (i : ℕ) (t η c s : ℝ), Sector w i t η →
      Principal w.o t c s → ∀ θ m n,
      let p := read (w.H i) (pose w.o t θ)
      let q := model w i t θ c s
      ‖light p m n-light q m n‖ ≤ L*error η m n ∧
      |expansion (entries p) m n-expansion (entries q) m n| ≤ L*error η m n := by
  obtain ⟨L,hL,he⟩ := estimate
  refine ⟨4+L,by linarith only [hL],?_⟩
  intro w i t η c s h hp θ m n p q
  have hq : ‖q‖ ≤ 1 := bound hp.unit ..
  obtain ⟨h₁,h₂,hj,hw⟩ := h.sample hp θ
  rw [error]
  split
  next hb =>
    have hu : η^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ h.small.1 h.small.2⟩
    obtain ⟨hl,hd⟩ := he hq hu h₂ m n
    have ha : ‖Tides.phase (entries p)‖ = 1 := by
      change ‖Tides.phase (pose w.o t θ)‖ = 1
      exact phase_norm (pose_valid (active h.time) θ)
    obtain ⟨hz,hk⟩ := quadratic ha hj hw m n hb
    rw [hk]
    refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ (light (flat p) m n) _).trans ?_,?_⟩
    · rw [add_mul]
      exact add_le_add hz hl
    linarith only [hd,sq_nonneg η]
  obtain ⟨hl,hd⟩ := he hq h.small h₁ m n
  constructor <;> linarith only [hl,hd,h.small.1]

end
end Tidal.Semicircle
