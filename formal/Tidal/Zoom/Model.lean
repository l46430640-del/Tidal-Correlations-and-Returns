import Tidal.Zoom.Fields

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

/-! The homogeneous fields solve both of the equations.
Use the same chart and the same inner product as in the radial metric. -/

def unit (i j : Axis) : ℝ := if i = j then 1 else 0

def model (m : Profile) (t r : ℝ) : Space :=
  pack (m.state t) (m.rho t) 0 (fun i => m.form t r (unit i))

theorem component_model (m : Profile) (i j : Axis) :
    read (component i j) (model m) = (fun t r => m.metric t r (unit i) (unit j)) := rfl

def center (p : Polar) : Space := pack p 1 0 unit

def seed (m : Profile) : Polar := ⟨m.N,1,0,m.P,0,0,m.h,m.z⟩

theorem model_center (m : Profile) : model m 0 0 = center (seed m) := by
  simp only [model,center,seed,Profile.state,m.initial.2.2.1,m.initial.2.2.2,
    Profile.rho,mul_zero,exp_zero,m.initial_form]

theorem homogeneous (m : Profile) : Solves law univ (model m) := by
  refine ⟨isOpen_univ,?_,?_⟩
  · intro t _ r
    apply temporal (p := m.state) (ρ := m.rho) (b := fun _ => 0)
      (C := fun s i => m.form s r (unit i)) (m.flow t) (m.drho t) _ (fun _ _ => m.time ..)
    simpa [Profile.state] using hasDerivAt_const t (0:ℝ)
  intro t _ r
  apply spatial (p := fun _ => m.state t) (d := m.rho t) (f := 0)
    (C := fun y i => m.form t y (unit i))
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [coords,Polar.turn,Profile.state,Polar.bend] <;>
      exact hasDerivAt_const ..
  intro i j
  simpa using m.space t r (unit i) j

theorem parameters (m : Profile) (t : ℝ) :
    m.N ≤ 1 ∧ |m.P| ≤ 1 ∧ |m.h₁ t| ≤ 1 ∧ |m.z₁ t| ≤ 1 := by
  have hv := m.vacuum
  have he := m.unit_at t
  have hh : m.N ≤ 1 := by nlinarith only [hv,sq_nonneg m.P,m.pos]
  refine ⟨hh,?_,?_,?_⟩ <;> apply (sq_le_one_iff_abs_le_one _).mp
  · linarith only [hv,sq_nonneg (1-2*m.N)]
  · linarith only [he,sq_nonneg (m.z₁ t)]
  linarith only [he,sq_nonneg (m.h₁ t)]

theorem row_bound (m : Profile) (t : ℝ) (v : Axis → ℝ) (i : Axis) :
    |timeRow (m.state t).rates v i| ≤ 2* |v i| := by
  obtain ⟨hn,hp,hh,_⟩ := parameters m t
  have hy : |m.P*m.h₁ t| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hp (abs_nonneg _) hh
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  cases i <;> simp only [timeRow,Profile.state,Polar.rates,tr,zero_mul,neg_zero,add_zero,
    zero_div,mul_zero,neg_mul,abs_mul,abs_neg] <;>
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _) <;>
    apply abs_le.mpr <;> constructor <;> linarith only [hl,hr,hn,m.pos]

theorem initial_bound (m : Profile) {B r : ℝ} (hr : r ∈ band B) (i j : Axis) :
    |m.form 0 r (unit i) j| ≤ 1+B := by
  have he : ∀ k, |unit i k| ≤ 1 := fun k => by simp [unit]; split <;> norm_num
  change |r| ≤ B at hr
  have hb := (abs_nonneg _).trans hr
  have ha : |m.twist| ≤ 1 := by
    have hh := (parameters m 0).2.2.2
    rw [m.initial.2.2.2] at hh
    rw [Profile.twist,abs_mul]
    exact mul_le_one₀ (parameters m 0).2.1 (abs_nonneg _) hh
  cases j <;> simp [Profile.form,Profile.vol,Profile.b,Profile.a,m.initial.1]
  all_goals first | exact (he _).trans (le_add_of_nonneg_right hb) | skip
  refine (abs_add_le ..).trans (add_le_add (he _) ?_)
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (he _)).trans
    ((mul_le_of_le_one_left (by positivity) ha).trans hr)

def envelope (B : ℝ) := (1+B)*exp (2*B)

theorem column (m : Profile) {B r t : ℝ} (ht : t ∈ band B) (hr : r ∈ band B)
    (i j : Axis) : |m.form t r (unit i) j| ≤ envelope B := by
  have hb := BianchiIX.ode_norm_le_gronwall_uIcc
    (t₀ := 0) (t := t) (K := 2) (ε := 0) (δ := 1+B)
    (f := fun s => m.form s r (unit i) j)
    (df := fun s => timeRow (m.state s).rates (m.form s r (unit i)) j)
    (fun s _ => m.time s r _ _) (by rw [Real.norm_eq_abs]; exact initial_bound m hr _ _)
    (fun s _ => by rw [Real.norm_eq_abs,Real.norm_eq_abs,add_zero]; exact row_bound ..)
  rw [gronwallBound_ε0,sub_zero,Real.norm_eq_abs] at hb
  have h0 := (abs_nonneg t).trans (show |t| ≤ B from ht)
  exact hb.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht two_pos.le)) (by positivity))

theorem bounded (m : Profile) {B : ℝ} (hb : 0 ≤ B) : Bounded B (envelope B) (model m) := by
  intro t ht r hr
  have hh : exp (2*B) ≤ envelope B := le_mul_of_one_le_left (exp_pos _).le (by linarith)
  have hu := (one_le_exp (by positivity : 0 ≤ 2*B)).trans hh
  have hp := zero_le_one.trans hu
  obtain ⟨hn,hp',h1,h2⟩ := parameters m t
  have hN := m.pos
  rw [model,pack,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  refine max_le ?_ (max_le ?_ (max_le (by simpa) ?_))
  · apply (pi_norm_le_iff_of_nonneg hp).mpr
    intro i
    fin_cases i <;> simp [coords,Profile.state,abs_of_pos hN,hu,hp] <;> apply le_trans _ hu <;> assumption
  · rw [Real.norm_eq_abs,Profile.rho,abs_of_pos (exp_pos _)]
    refine le_trans (exp_le_exp.mpr ?_) hh
    nlinarith only [hn,hN,(abs_le.mp (show |t| ≤ B from ht)).2,hb]
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  exact fun j => column m ht hr i j

end
end Tidal.Zoom
