import Tidal.Pulse.Detect

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! The right endpoint has passed the last test level. On a full
sweep the left endpoint is strictly before both cuts. -/

def endTest (x : Core ℝ) (h : ℝ) : Prop :=
  0 < x.mid ∧ x.mid < x.y h ∧ (1/2 < x.r → x.mid < x.stop ∧ x.stop < x.y h)

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
variable {θ : ι → ℝ} {x : Core s.K} {δ : ℝ}

theorem end_read {t : ι → ℝ} (e : Epoch s a j C) (m : Anchor s a j x)
    (ht : t = fun i => crest (a i) (j i))
    (hp : 0 < δ) (ha : ∀ᶠ i in s.u, δ ≤ |sin (θ i)|) :
    Read s (fun i => (atPoint a t θ i).h) (x.P/|x.P|) := by
  subst t
  let u i := crest (a i) (j i)
  obtain ⟨h,z,hh,hz,_⟩ := angles s a u θ
  obtain ⟨d,hd,_⟩ := read_dir s a j
  have h1 : d*x.P = |x.P| := (hd.mul m.P).eq m.P.abs (.of_forall fun i => (orientation _ _).2.1)
  have he := tiny (s := s) (f := fun i => |(a i).o.s (u i)|) (by norm_num : (0:ℝ)<1/2) (by
    filter_upwards [e.height,e.control] with i hi hc
    exact (by linarith only [hi] : 1/2*s.height i ≤ (a i).T (j i)/2).trans (crest_high hc.late _))
  have hu := (compressed hd (.of_forall fun i => Ioo_subset_Icc_self (top (a i) (j i)).1)
    hp ha he hh hz).1
  have hv : d = x.P/|x.P| := by
    rw [eq_div_iff m.speed.ne']
    apply mul_right_cancel₀ m.sweep.nz
    rw [mul_right_comm,h1,← sq,sq_abs,sq]
  rw [← hv,← hu]
  exact hh

theorem end_good (e : Epoch s a j C) (m : Anchor s a j x)
    (hp : 0 < δ) (ha : ∀ᶠ i in s.u, δ ≤ |sin (θ i)|) :
    ∀ᶠ i in s.u, endTest (origin (a i) (j i)) (pose (a i).o (crest (a i) (j i)) (θ i)).h := by
  have hh := m.read_y (end_read e m rfl hp ha)
  have he : x.y (x.P/|x.P|) = x.k := by
    rw [Core.y,Core.k,← mul_div_assoc,← sq,← sq_abs,sq, mul_div_cancel_right₀ _ m.speed.ne']
  rw [he] at hh
  obtain ⟨h0,h1,h2,h3⟩ := m.split
  refine (m.read_mid.positive (h0.trans h1)).and ((m.read_mid.lt hh h2).and
    (Ultrafilter.eventually_imp.mpr ?_))
  intro hi
  obtain ⟨_,hl,he⟩ := (hi.and m.live).exists
  obtain ⟨h4,h5⟩ := m.plus (he.mp hl)
  exact (m.read_mid.lt m.read_stop (h3.trans h4)).and (m.read_stop.lt hh h5)

theorem start_good (e : Prior s a j C) (m : Anchor s a j x) (hj : ∀ᶠ i in s.u, j i ≠ 0)
    (hp : 0 < δ) (ha : ∀ᶠ i in s.u, δ ≤ |sin (θ i)|) :
    ∀ᶠ i in s.u, (origin (a i) (j i)).y (pose (a i).o (beginAt (a i) (j i)) (θ i)).h < 0 := by
  obtain ⟨w,hw⟩ := e.base
  have hh := end_read e hw rfl hp ha
  have hr := m.read_y (hh.congr (g := fun i => (pose (a i).o (beginAt (a i) (j i)) (θ i)).h)
    (hj.mono fun i hi => by simp [beginAt,hi,atPoint]))
  have hn := (hw.P.mul m.P).le (Read.zero s) (hj.mono fun i hi => by
    have ht := ((a i).chain (j i-1)).reversal.le
    rwa [Nat.sub_add_cancel (by omega)] at ht)
  apply hr.lt (Read.zero s)
  unfold Core.y
  rw [← mul_div_assoc,mul_comm x.P]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (hn.lt_of_ne (mul_ne_zero hw.sweep.nz m.sweep.nz)) hw.speed) (mul_pos two_pos m.pos)

end
end Tidal.Pulse
