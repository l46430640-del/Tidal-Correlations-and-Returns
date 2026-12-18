import Tidal.Rotate.Model

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

namespace Rotation
variable (g : Rotation) (u r : ℝ)

theorem fields : ‖coords (g.state u)‖ ≤ 1 := by
  obtain ⟨hn,hn',hd,_⟩ := g.limits u
  obtain ⟨_,hp,hh,hz⟩ := parameters g.m u
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  fin_cases k <;> simp [state,coords,Profile.state,hp,hh,hz,hd,abs_of_nonneg hn,hn']

theorem rates : ‖coords (g.state u).flow‖ ≤ 1 := by
  obtain ⟨hn,hn',hd,_⟩ := g.limits u
  obtain ⟨_,hp,hh,hz⟩ := parameters g.m u
  have hf : |2*g.n u-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hn,hn']
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  fin_cases k <;> simp [state,coords,Profile.state,Polar.flow]
  · linarith only [(sq_le_one_iff_abs_le_one _).mpr hd]
  · exact mul_le_one₀ hd (abs_nonneg _) hf
  · exact mul_le_one₀ hp (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr hz)
  exact mul_le_one₀ (mul_le_one₀ hp (abs_nonneg _) hz) (abs_nonneg _) hh

theorem row (v : Axis → ℝ) (i : Axis) :
    |timeRow (g.state u).rates v i| ≤ 3*‖v‖ := by
  obtain ⟨hn,hn',hd,_⟩ := g.limits u
  obtain ⟨_,hp,hh,_⟩ := parameters g.m u
  have hy : |g.m.P*g.m.h₁ u| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hp (abs_nonneg _) hh
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  have aux {a : ℝ} (ha : |a| ≤ 2) (j) : |a*v j| ≤ 2*‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul ha (norm_le_pi_norm v j) (abs_nonneg _) two_pos.le
  have ha : |g.D u*v .B| ≤ ‖v‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans (norm_le_pi_norm v _)
  cases i <;> simp only [timeRow,state,Profile.state,Polar.rates,tr,zero_mul,neg_zero,zero_div,
    add_zero,two_mul,add_halves]
  all_goals first | apply le_trans (abs_add_le ..)
                    apply le_trans (add_le_add (aux _ _) ha)
                    | apply le_trans (aux _ _)
  all_goals first | linarith only [norm_nonneg v] | rw [abs_le]; constructor <;>
    linarith only [hl,hr,hn,hn']

theorem bound_time : ‖law.time (g.model u r)‖ ≤ 3*‖g.model u r‖ := by
  let x := g.model u r
  have hx : 1 ≤ ‖x‖ := by
    have hh := norm_le_pi_norm x.1 1
    refine le_trans ?_ (hh.trans (norm_fst_le x))
    change 1 ≤ ‖(1:ℝ)‖
    rw [norm_one]
  have hr : |g.ρ u| ≤ ‖x‖ := (norm_fst_le x.2).trans (norm_snd_le x)
  have hb : |g.drift u| ≤ ‖x‖ := (norm_fst_le x.2.2).trans
    ((norm_snd_le x.2).trans (norm_snd_le x))
  obtain ⟨hn,hn',hd,_⟩ := g.limits u
  have hp := (parameters g.m u).2.1
  have hu : ‖x‖ ≤ 3*‖x‖ := by linarith
  simp only [law,Zoom.time]
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def]
  refine max_le ((g.rates u).trans (hx.trans hu)) (max_le ?_ (max_le ?_ ?_))
  · change |g.n u*g.ρ u| ≤ _
    rw [abs_mul,abs_of_nonneg hn]
    exact (mul_le_of_le_one_left (abs_nonneg _) hn').trans (hr.trans hu)
  · change |g.m.P*g.D u-g.drift u*(2*g.n u-1)| ≤ _
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul]
    have hf : |2*g.n u-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith only [hx,mul_le_one₀ hp (abs_nonneg _) hd,
      (mul_le_of_le_one_right (abs_nonneg (g.drift u)) hf).trans hb]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  apply (g.row u (x.2.2.2 i) j).trans
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans
    ((norm_snd_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x)))) (by norm_num)


variable {M : ℝ}

theorem initial_bound (hr : r ∈ band M) : ‖g.model 0 r‖ ≤ 1+M := by
  have he (v) : g.form 0 r v = g.m.form 0 r v := by
    funext i
    cases i <;> simp [form,(g.initial (v .Y) (v .B)).1,(g.initial (v .Y) (v .B)).2,
      Profile.form,Profile.b,Profile.a,g.m.initial.1]
  have hm := (abs_nonneg r).trans (show |r| ≤ M from hr)
  have h1 : 1 ≤ 1+M := by linarith
  rw [model,pack,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  refine max_le ((g.fields 0).trans h1) (max_le ?_ (max_le ?_ ?_))
  · simpa [ρ,g.start.1]
  · simp [drift,(g.initial 0 1).1]; positivity
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  simp only [he]
  exact Zoom.initial_bound g.m hr i k

def envelope (M : ℝ) := (1+M)*exp (3*M)

theorem bounded (hM : 0 ≤ M) : Bounded M (envelope M) g.model := by
  intro t ht r hr
  have h := BianchiIX.ode_norm_le_gronwall_uIcc
    (t₀ := 0) (t := t) (K := 3) (ε := 0) (δ := 1+M)
    (f := fun s => g.model s r)
    (df := fun s => law.time (g.model s r))
    (fun s _ => g.homogeneous.time s trivial r) (g.initial_bound _ hr)
    (fun s _ => by rw [add_zero]; exact g.bound_time s r)
  rw [gronwallBound_ε0,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by norm_num))) (by positivity))

end Rotation

end
end Tidal.Zoom
