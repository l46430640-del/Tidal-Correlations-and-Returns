import Tidal.March.Grid

open Set Filter Topology Real
namespace Tidal.March
noncomputable section
open scoped Classical ContDiff
open Stability

/-! Joint smoothness follows by differentiating the entire sequence
of spatial jets at once. Time zero is interior to the result. -/

abbrev Plane := ℝ × ℝ

variable {ι : Type} [Fintype ι] {E : Law ι} {f : Row ι}
  {B L P δ t : ℝ} {p : Plane}

theorem localSide (p : Plane) :
    ∀ᶠ q in 𝓝 p, ∃ a, Side a p.1 ∧ Side a q.1 := by
  rcases lt_trichotomy p.1 0 with h|h|h
  · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with q hq
    exact ⟨-1,by simpa [orient,h] using sameSide p.1,by
      simpa [orient,show q.1 < 0 from hq] using sameSide q.1⟩
  · exact Eventually.of_forall fun q => ⟨orient q.1,⟨(sameSide q.1).unit,by simp [h]⟩,
      sameSide q.1⟩
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with q hq
  exact ⟨1,by simpa [orient,not_lt.mpr h.le] using sameSide p.1,by
    simpa [orient,not_lt.mpr (show 0 < q.1 from hq).le] using sameSide q.1⟩

def differential (a b : Vec ι) : Plane →L[ℝ] Vec ι :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

theorem inside (hp : |p.1| < δ) : ∀ᶠ q in 𝓝 p, |q.1| < δ :=
  continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hp)

theorem gradient (c : Courant E B L δ) (s : Start f B P) (hp : |p.1| < δ) (k : ℕ) :
    HasFDerivAt (profile E L f k) (differential (flux E L (profile E L f) k p)
      (profile E L f (k+1) p)) p := by
  let u := profile E L f
  let w := flux E L u
  obtain ⟨C,hC,h⟩ := time_estimate c s k
  obtain ⟨D,hD,d⟩ := time_estimate c s (k+1)
  obtain ⟨M,hM,m⟩ := space_estimate c s k
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let b (q : Plane) := (M+C)*‖q-p‖ + (D*‖q-p‖^2+‖q-p‖*‖w (k+1) p‖)
  have hb : Continuous b := by unfold b; fun_prop
  have hb' : b p < ε := by simpa [b]
  filter_upwards [inside hp,localSide p,hb.continuousAt.eventually (gt_mem_nhds hb')]
    with q hq ha he
  obtain ⟨a,ha,ha'⟩ := ha
  let r : Plane := (q.1,p.2)
  have ht : |q.1-p.1| ≤ ‖q-p‖ := norm_fst_le (q-p)
  have hx : |q.2-p.2| ≤ ‖q-p‖ := norm_snd_le (q-p)
  have hv : ‖u (k+1) r-u (k+1) p‖ ≤ D*‖q-p‖^2 + ‖q-p‖*‖w (k+1) p‖ := by
    apply (norm_le_norm_sub_add _ ((q.1-p.1) • w (k+1) p)).trans
    rw [norm_smul,Real.norm_eq_abs]
    refine add_le_add ((d ha ha' hp.le hq.le p.2).trans ?_) (by gcongr)
    rw [← sq_abs]
    gcongr
  change ‖u k q - u k p - ((q.1-p.1) • w k p + (q.2-p.2) • u (k+1) p)‖ ≤ ε*‖q-p‖
  have eid : u k q - u k p - ((q.1-p.1) • w k p + (q.2-p.2) • u (k+1) p) =
      (u k q-u k r - (q.2-p.2) • u (k+1) r + (u k r-u k p - (q.1-p.1) • w k p)) +
        (q.2-p.2) • (u (k+1) r-u (k+1) p) := by rw [smul_sub]; abel
  rw [eid]
  apply le_trans _ (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,show b q*‖q-p‖ = M*‖q-p‖^2+C*‖q-p‖^2+
    ‖q-p‖*(D*‖q-p‖^2+‖q-p‖*‖w (k+1) p‖) by unfold b; ring]
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ((m hq.le p.2 q.2).trans ?_)
    ((h ha ha' hp.le hq.le p.2).trans ?_))) (mul_le_mul hx hv (norm_nonneg _) (norm_nonneg _))
  · rw [← sq_abs]; gcongr
  rw [← sq_abs]; gcongr

theorem regular (c : Courant E B L δ) (s : Start f B P) (hp : |p.1| < δ) (k : ℕ) :
    ContDiffAt ℝ ∞ (profile E L f k) p := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨{q | |q.1| < δ},inside hp,fun q hq =>
      (gradient c s hq k).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    let u := profile E L f
    let w := flux E L u
    have hw : ContDiffAt ℝ n (w k) p := by
      have hu : ContDiffAt ℝ n
          (fun q i => (u (Fin.val (n := k+1) i) q,u (i.val+1) q,u (i.val+1) q)) p :=
        contDiffAt_pi.mpr fun i => (ih _).prodMk ((ih _).prodMk (ih _))
      exact ((lift_smooth (combine_smooth E L) k).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp p hu
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun q => differential (w k q) (u (k+1) q),
      ⟨{q | |q.1| < δ},inside hp,fun q hq => gradient c s hq k⟩,?_⟩
    exact (contDiffAt_const.smulRight hw).add (contDiffAt_const.smulRight (ih _))

abbrev Field (ι : Type) := Plane → Vec ι

def dt (v : Field ι) (p : Plane) := fderiv ℝ v p (1,0)

def dx (v : Field ι) (p : Plane) := fderiv ℝ v p (0,1)

def slice (v : Field ι) (t x : ℝ) := v (t,x)

structure Solves (E : Law ι) (P : ℝ) (U : Set ℝ) (v : Field ι) : Prop where
  smooth : ∀ {p : Plane}, p.1 ∈ U → ContDiffAt ℝ ∞ v p
  period : ∀ {t}, t ∈ U → Function.Periodic (slice v t) P
  flow : ∀ {p : Plane}, p.1 ∈ U → dt v p = E.F (v p) - E.V (v p)*dx v p

def band (t δ : ℝ) := {s | |s-t| < δ}

theorem local_zero (c : Courant E B L δ) (s : Start f B P) :
    ∃ v, Solves E P (band 0 δ) v ∧ slice v 0 = f := by
  let u := profile E L f
  have hp {t : ℝ} (h : t ∈ band 0 δ) : |t| < δ := by simpa [band] using h
  refine ⟨u 0,⟨fun h => regular c s (hp h) _,?_,?_⟩,?_⟩
  · intro t ht x
    unfold slice u profile
    congr 1
    funext h
    rw [iteratedDeriv_zero]
    exact rows_period s.repeats _ _
  · intro p h
    have hd := (gradient c s (hp h) 0).fderiv
    change fderiv ℝ (u 0) p = differential (flux E L u 0 p) (u 1 p) at hd
    unfold dt dx
    rw [hd]
    change (1:ℝ) • flux E L u 0 p + (0:ℝ) • u 1 p =
      E.F (u 0 p) - E.V (u 0 p)*((0:ℝ) • flux E L u 0 p + (1:ℝ) • u 1 p)
    have he : (1/2:ℝ) • (u 1 p + u 1 p) = u 1 p := by module
    simp only [one_smul,zero_smul,add_zero,zero_add,flux,lift,combine,Fin.val_zero,sub_self,
      smul_zero,he]
  · funext x
    unfold slice u profile
    simp only [line,count,abs_zero,zero_div,Nat.floor_zero,rows,iteratedDeriv_zero]
    exact tendsto_const_nhds.limUnder_eq

def move (t : ℝ) (p : Plane) := p-(t,0)

theorem local_solution (E : Law ι) (hB : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {P : ℝ} {f : Row ι}, Start f B P →
      ∀ t, ∃ v, Solves E P (band t δ) v ∧ slice v t = f := by
  obtain ⟨L,δ,c⟩ := courant E hB
  refine ⟨δ,c.time,fun {P f} s t => ?_⟩
  obtain ⟨u,hu,he⟩ := local_zero c s
  have hp {p : Plane} (h : p.1 ∈ band t δ) : (move t p).1 ∈ band 0 δ := by
    change |p.1-t-0| < δ
    rwa [sub_zero]
  refine ⟨u ∘ move t,⟨fun h => (hu.smooth (hp h)).comp _ (contDiffAt_id.sub
    contDiffAt_const),?_,?_⟩,?_⟩
  · intro a ha x
    simpa [slice,move] using hu.period (hp (p := (a,x)) ha) x
  · intro p h
    have hd : HasFDerivAt (move t) (ContinuousLinearMap.id ℝ Plane) p :=
      (hasFDerivAt_id p).sub_const (t,0)
    have hf := (((hu.smooth (hp h)).differentiableAt (by simp)).hasFDerivAt.comp p hd).fderiv
    unfold dt dx
    rw [hf]
    exact hu.flow (hp h)
  · rw [← he]
    funext x
    change u (t-t,x-0) = u (0,x)
    simp

end
end Tidal.March
