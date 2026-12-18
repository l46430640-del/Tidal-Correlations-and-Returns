import Tidal.Pulse.Arc

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! The length of a sweep costs only a polynomial in its area
time. The same bound applies to both sides of the central zero. -/

theorem mean {f g : ℝ → ℝ} {t u : ℝ}
    (h : ∀ x ∈ uIcc t u, HasDerivAt f (g x) x) :
    ∃ x ∈ uIcc t u, f u-f t = (u-t)*g x := by
  have aux (t u : ℝ) (hlt : t < u) (h : ∀ x ∈ Icc t u, HasDerivAt f (g x) x) :
      ∃ x ∈ Icc t u, f u-f t = (u-t)*g x := by
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hlt
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => h x (Ioo_subset_Icc_self hx))
    exact ⟨x,Ioo_subset_Icc_self hx,by rw [he,mul_div_cancel₀ _ (sub_pos.mpr hlt).ne']⟩
  rcases lt_trichotomy t u with hl|rfl|hl
  · rw [uIcc_of_le hl.le] at h ⊢
    exact aux t u hl h
  · exact ⟨t,left_mem_uIcc,by ring⟩
  rw [uIcc_of_ge hl.le] at h ⊢
  obtain ⟨x,hx,he⟩ := aux u t hl h
  exact ⟨x,hx,by linarith only [he]⟩

variable {a : Train} {i : ℕ} {t u C : ℝ}

theorem tile (ht : t ∈ Duration.slot a i) : a.o.a ≤ t ∧
    a.T (i-1) ≤ a.o.T t ∧ a.o.T t ≤ a.T (i+1) := by
  have hh := (a.starts _).trans ht.1
  exact ⟨hh,a.o.T_le (a.starts _) ht.1,a.o.T_le hh ht.2⟩

theorem duration (h : Tail a.o C) (ht : t ∈ Duration.slot a i) (hu : u ∈ Duration.slot a i) :
    |u-t| ≤ a.T (i+1)^3 := by
  have hs (x) (hx : x ∈ uIcc t u) := tile (show x ∈ Duration.slot a i from uIcc_subset_Icc ht hu hx)
  obtain ⟨x,hx,he⟩ := mean (t := t) (u := u) (fun x hx => a.o.dT (hs x hx).1)
  have hb := hs x hx
  have ht0 : 0 ≤ a.o.T t := by linarith [(h.large _ (tile ht).1).1]
  have hu0 : 0 ≤ a.o.T u := by linarith [(h.large _ (tile hu).1).1]
  have hg : 0 ≤ a.o.T x := by linarith [(h.large _ hb.1).1]
  have hh : 1 ≤ a.o.n x*a.T (i+1)^2 :=
    (h.coarse _ hb.1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hg hb.2.2 2) (a.o.npos hb.1).le)
  have hd : |u-t| * a.o.n x ≤ a.T (i+1) := by
    rw [← abs_of_pos (a.o.npos hb.1),← abs_mul,← he,abs_le]
    constructor <;> linarith only [(tile ht).2.2,(tile hu).2.2,ht0,hu0]
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg (u-t)),
    mul_le_mul_of_nonneg_right hd (sq_nonneg (a.T (i+1)))]

def upperWall (o : Orbit) (x : ℝ) := o.R x*cosh (o.s x)

theorem wall (o : Orbit) (ht : o.a ≤ t) :
    |o.j t| ≤ upperWall o t ∧ upperWall o t ≤ exp (|o.s t|-o.T t) := by
  have hp := o.rpos ht
  rw [Orbit.j,abs_mul,abs_of_pos hp,abs_sinh,upperWall,← cosh_abs (o.s t),
    sub_eq_neg_add,exp_add,o.area_eq ht]
  have he := abs_nonneg (o.s t)
  constructor <;> apply mul_le_mul_of_nonneg_left _ hp.le
  · linarith only [cosh_sub_sinh |o.s t|,exp_pos (-|o.s t|)]
  linarith only [cosh_add_sinh |o.s t|,sinh_nonneg_iff.mpr he]

theorem wall_short (ht : t ∈ arc a i) (hs : |a.o.s t| ≤ a.T (i-1)/4) :
    |a.o.j t| ≤ upperWall a.o t ∧ upperWall a.o t ≤ exp (-(a.T (i-1)/2)) := by
  obtain ⟨ha,hb⟩ := wall _ (active ht)
  exact ⟨ha,hb.trans (exp_le_exp.mpr (by linarith [(tile (arc_slot ht)).2.1,abs_nonneg (a.o.s t)]))⟩

def thin (a : Train) (i : ℕ) := |a.T (i+1)|^3 * exp (-a.T (i-1))

theorem freeze (h : Tail a.o C) (ht : t ∈ arc a i) (hs : |a.o.s t| ≤ a.T (i-1)/4) :
    |a.o.p t-a.o.p (a.z i)| ≤ thin a i ∧ |a.o.h t-a.H i| ≤ thin a i := by
  have hr (x) (hx : x ∈ uIcc (a.z i) t) :=
    wall_short (inner ht hx).1 ((inner ht hx).2.trans hs)
  have hb := duration h (arc_slot (contains a i)) (arc_slot ht)
  have hv : |t-a.z i| ≤ |a.T (i+1)|^3 := by
    rwa [abs_of_nonneg (show 0 ≤ a.T (i+1) by unfold Train.T; linarith [(h.large _ (a.starts (i+1))).1])]
  have he : exp (-a.T (i-1)) = exp (-(a.T (i-1)/2))^2 := by
    rw [sq,← exp_add]; congr 1; ring
  unfold thin
  rw [he]
  constructor
  · have hp (x) (hx : x ∈ uIcc (a.z i) t) :
        HasDerivAt a.o.p (-a.o.j x*upperWall a.o x) x := by
      convert! (a.o.flow x (active (inner ht hx).1)).hp using 1
      unfold Orbit.j upperWall
      ring
    obtain ⟨x,hx,hh⟩ := mean hp
    rw [hh,abs_mul,abs_mul,abs_neg,abs_of_nonneg ((abs_nonneg _).trans (hr x hx).1)]
    refine mul_le_mul hv ?_ (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hr x hx).1)) (by positivity)
    rw [sq]
    exact mul_le_mul ((hr x hx).1.trans (hr x hx).2)
      (hr x hx).2 ((abs_nonneg _).trans (hr x hx).1) (exp_pos _).le
  obtain ⟨x,hx,hh⟩ := mean (t := a.z i) (u := t) (fun _ hx => a.o.dh (active (inner ht hx).1))
  rw [Train.H,hh,abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (a.o.j x)),abs_of_pos (two_pos : (0:ℝ)<2)]
  refine mul_le_mul hv ?_ (by positivity) (by positivity)
  have hl := pow_le_pow_left₀ (abs_nonneg _) ((hr x hx).1.trans (hr x hx).2) 2
  rw [sq_abs] at hl
  linarith [sq_nonneg (a.o.j x)]

end
end Tidal.Pulse
