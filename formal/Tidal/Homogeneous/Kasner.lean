import Tidal.Homogeneous.Spectrum

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Homogeneous
noncomputable section
open scoped NNReal

open Real Quadrature AreaWave Evolve Amplify
open scoped ContDiff ENat
variable {g G : World} {P t s x y A B C α β q : ℝ} {p : Weaver.Point}

def parameter (g : World) (β : ℝ) := momentum g 0/(2*β)

theorem shape (h : Branch P g) (r : Roots g α β) :
    let q := parameter g β
    1 < q ∧ q = √(α/β) ∧ α = β*q^2 ∧ ∀ t, momentum g t = 2*β*q := by
  have hb := r.positive
  let q := parameter g β
  have hp : 0 < q := div_pos (h.p_pos _) (by positivity)
  have hs : q^2 = α/β := by
    rw [show q = momentum g 0/(2*β) from rfl,div_pow,← r.prod]
    field_simp
    ring
  have ho := (one_lt_div hb).mpr r.ordered
  rw [← hs] at ho
  refine ⟨by change 1 < q; nlinarith,?_,?_,fun t => ?_⟩
  · change q = _
    rw [← hs,sqrt_sq hp.le]
  · change α = β*q^2
    rw [hs,mul_div_cancel₀ _ hb.ne']
  rw [h.p_eq t 0,parameter,mul_div_cancel₀ _ (by positivity)]

theorem Branch.kasner (h : Branch P g) (r : Roots g α β) (t : ℝ) :
    let q := parameter g β
    let p := momentum g t
    let s := p+2*energy g t
    (-p)/s = Taub.lo q ∧ (p+2*β)/s = Taub.mid q ∧ (p+2*α)/s = Taub.hi q := by
  obtain ⟨hq,_,ha,hp⟩ := Homogeneous.shape h r
  have hh := r.positive
  have hd : 0 < Taub.d (parameter g β) := by unfold Taub.d; nlinarith
  dsimp only
  have he : momentum g t+2*energy g t = 2*β*Taub.d (parameter g β) := by
    rw [hp,← r.sum,ha,Taub.d]; ring
  rw [he,hp,ha,Taub.lo,Taub.mid,Taub.hi]
  refine ⟨?_,?_,?_⟩ <;> field_simp
  ring

theorem Branch.light (h : Branch P g) (r : Roots g α β) (t x : ℝ) :
    AreaWave.a g.v (t,x) ≤ β⁻¹*exp (-t) := by
  have he : g.density (t,x) = density g t := by
    rw [World.density,World.ell,l,h.sheet]; rfl
  rw [← g.light,he,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (exp_pos _).le r.positive (r.between t).1.le

end
end Tidal.Homogeneous
