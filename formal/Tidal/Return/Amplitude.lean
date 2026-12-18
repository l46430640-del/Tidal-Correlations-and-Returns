import Tidal.Return.Zeros

open Set Filter Topology Real
namespace Tidal.Turn.Orbit
noncomputable section
variable (o : Orbit) {t u : ℝ}

/-!
An area-time slab replaces the comparison with the untwisted oscillator.
If the amplitude is bounded, its small increment on every late unit slab
forces a lower bound on n/R. But at a zero this prevents the velocity
from leaving the kinetic region fast enough.
-/

theorem sp_le (ht : o.a ≤ t) {D : ℝ} (hd : o.amp t ≤ D) :
    |o.s t*o.p t| ≤ D*o.R t := by
  have hr := o.rpos ht
  have he := (div_le_iff₀ (sq_pos_of_pos hr)).mp hd
  have hs : |o.s t| ≤ |sinh (o.s t)| := by
    rw [abs_sinh]
    exact self_le_sinh_iff.mpr (abs_nonneg _)
  apply le_of_mul_le_mul_left _ hr
  rw [abs_mul]
  calc
    _ ≤ |o.j t| * |o.p t| := by
      rw [j, abs_mul, abs_of_pos hr, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hr.le) (abs_nonneg _)
    _ ≤ o.e t := by
      unfold e
      linarith only [sq_nonneg (|o.p t|-|o.j t|), sq_abs (o.p t), sq_abs (o.j t),
        sq_nonneg (o.p t), sq_nonneg (o.j t)]
    _ ≤ _ := by linarith only [he]

def floorAmp := o.amp o.a * exp (-1)^2

theorem slab {D : ℝ} (ht : o.a ≤ t) (hu : t ≤ u) (hT : o.T u = o.T t + 1)
    (hd : o.amp u ≤ D) :
    o.floorAmp * o.R t ≤ (o.amp u - o.amp t) * o.R t + 2*D*o.n t := by
  have hr := o.rpos ht
  have hD := (o.amp_pos (ht.trans hu)).trans_le hd
  let W (x : ℝ) := o.n x*(o.s x*o.p x+D*o.R t)
  have hw (x : ℝ) (hx : x ∈ Icc t u) :
      |o.s x*o.p x| ≤ D*o.R t := by
    have ha := ht.trans hx.1
    exact (o.sp_le ha ((o.amp_le ha hx.2).trans hd)).trans
      (mul_le_mul_of_nonneg_left (o.R_le ht hx.1) hD.le)
  have hW : W t ≤ 2*D*o.n t*o.R t := by
    unfold W
    linarith only [mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self _) (hw t (left_mem_Icc.mpr hu))) (o.npos ht).le]
  have hW' : 0 ≤ W u := mul_nonneg (o.npos (ht.trans hu)).le
    (by linarith [(abs_le.mp (hw u (right_mem_Icc.mpr hu))).1])
  have hl := deriv_compare (f := W)
      (g := fun x => o.R t^2*(o.amp x - o.floorAmp*o.T x)) hu fun x hx => by
    have ha := ht.trans hx.1
    have q := o.flow _ ha
    have hn := q.lapse
    have hrx := q.area
    have hE : o.floorAmp*o.R t^2 ≤ o.e x := by
      have ha' : exp (-1)*o.R t ≤ o.R x := by
        rw [← o.area_eq ht, ← o.area_eq ha, ← exp_add, exp_le_exp]
        linarith [o.T_le ha hx.2]
      unfold floorAmp
      rw [mul_assoc, ← mul_pow]
      refine le_trans (mul_le_mul (o.amp_le le_rfl ha)
        (pow_le_pow_left₀ (by positivity) ha' 2) (sq_nonneg _) (o.amp_pos ha).le) ?_
      rw [amp, div_mul_cancel₀ _ (sq_pos_of_pos hrx).ne']
    have hk : 2*o.n x*o.p x^2 ≤ o.R t^2*(2*o.n x*o.p x^2/o.R x^2) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrx.le
        (o.R_le ht hx.1) 2) (by positivity : 0 ≤ 2*o.n x*o.p x^2/o.R x^2))
      rw [mul_div_cancel₀ _ (sq_pos_of_pos hrx).ne']
    have hs : 0 ≤ o.s x*o.p x+D*o.R t := by linarith [(abs_le.mp (hw x hx)).1]
    refine ⟨_, _, q.hn.mul ((q.hs.mul q.hp).add_const (D*o.R t)),
      ((o.damp ha).sub ((o.dT ha).const_mul o.floorAmp)).const_mul (o.R t^2), ?_⟩
    unfold e j at hE
    linarith only [hk, mul_le_mul_of_nonneg_left hE hn.le,
      mul_le_mul_of_nonneg_left (radial_force (o.s x)).1 (by positivity : 0 ≤ o.n x*o.R x^2),
      mul_nonneg q.twist.le hs]
  rw [hT] at hl
  apply le_of_mul_le_mul_left _ hr
  linarith only [hl, hW, hW']

theorem potential_rate (ht : o.a ≤ t) {D : ℝ} (hd : o.amp t ≤ D) :
    ∃ v, HasDerivAt (fun x => sinh (o.s x)^2) v t ∧ v ≤ D*(D+1)*o.R t := by
  have hD := (o.amp_pos ht).trans_le hd
  have hr := o.rpos ht
  have hc : cosh (o.s t) ≤ D+1 := by
    rw [← sq_le_sq₀ (cosh_pos _).le (by positivity), cosh_sq]
    rw [o.amp_eq ht] at hd
    linarith [sq_nonneg (o.p t/o.R t), sq_nonneg D]
  have hp : 2*o.p t*sinh (o.s t) ≤ D*o.R t := by
    have he := (div_le_iff₀ (sq_pos_of_pos hr)).mp hd
    unfold e j at he
    apply le_of_mul_le_mul_left _ hr
    linarith only [he, sq_nonneg (o.p t-o.R t*sinh (o.s t))]
  refine ⟨_, (o.flow _ ht).hs.sinh.pow 2, ?_⟩
  norm_num
  linarith only [mul_le_mul hp hc (cosh_pos _).le (by positivity)]

theorem kinetic_gain (ht : o.a ≤ t) (hz : o.s t = 0) (hu : t ≤ u) {C : ℝ} (hc : 0 < C)
    (hT : o.T u - o.T t = o.amp o.a / (2*C))
    (hg : ∀ x ∈ Icc t u, ∃ v, HasDerivAt (fun y => sinh (o.s y)^2) v x ∧ v ≤ C*o.n x) :
    o.amp o.a * (o.amp o.a/(2*C)) ≤ o.amp u-o.amp t := by
  have he := deriv_compare (f := fun x => o.amp o.a * o.T x) (g := o.amp) hu fun x hx => by
    have ha := ht.trans hx.1
    have hs : sinh (o.s x)^2 ≤ o.amp o.a/2 := by
      have h := deriv_compare (f := fun y => sinh (o.s y)^2) (g := fun y => C*o.T y)
        hx.1 fun y hy => by
          obtain ⟨v,hv,hv'⟩ := hg y ⟨hy.1,hy.2.trans hx.2⟩
          exact ⟨_,_,hv,(o.dT (ht.trans hy.1)).const_mul C,hv'⟩
      rw [hz,sinh_zero] at h
      linarith only [h, mul_le_mul_of_nonneg_left (o.T_le ha hx.2) hc.le,
        (eq_div_iff (by positivity : 2*C ≠ 0)).mp hT]
    have hm := o.amp_le le_rfl ha
    rw [o.amp_eq ha, div_pow] at hm
    refine ⟨_, _, (o.dT ha).const_mul _, o.damp ha, ?_⟩
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_right hm (o.npos ha).le,
      mul_le_mul_of_nonneg_right hs (o.npos ha).le]
  rw [← hT, mul_sub]
  exact he

theorem amplitude : Tendsto o.amp atTop atTop := by
  have hD := o.amp_pos le_rfl
  have hf : 0 < o.floorAmp := by unfold floorAmp; positivity
  let S := o.amp '' Ici o.a
  have hs : S.Nonempty := ⟨o.amp o.a, o.a, self_mem_Ici, rfl⟩
  have ub : ¬ BddAbove S := by
    intro h
    let D := sSup S
    have hd : ∀ x, o.a ≤ x → o.amp x ≤ D := fun x hx => le_csSup h ⟨x,hx,rfl⟩
    have hp := hD.trans_le (hd _ le_rfl)
    let C := (D*(D+1))*(4*D/o.floorAmp)
    have hc : 0 < C := by unfold C; positivity
    let ε := min (o.floorAmp/2) (o.amp o.a * (o.amp o.a/(2*C)))
    have he : 0 < ε := by unfold ε; positivity
    obtain ⟨_,⟨b,hb,rfl⟩,hb'⟩ := exists_lt_of_lt_csSup hs (show D-ε < D by linarith)
    have hn (x : ℝ) (hx : b ≤ x) : o.R x ≤ 4*D/o.floorAmp*o.n x := by
      have ha : o.a ≤ x := le_trans hb hx
      obtain ⟨y,hy,hy'⟩ := o.time_after ha (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
      have hgain : o.amp y-o.amp x ≤ o.floorAmp/2 := by
        linarith only [hb', hd y (ha.trans hy), o.amp_le hb hx, show ε ≤ o.floorAmp/2 from min_le_left ..]
      rw [div_mul_eq_mul_div, le_div_iff₀ hf]
      linarith only [o.slab ha hy hy' (hd y (ha.trans hy)),
        mul_le_mul_of_nonneg_right hgain (o.rpos ha).le]
    obtain ⟨t,ht,hz⟩ := o.zero_later hb
    have ha : o.a ≤ t := le_trans hb ht.le
    obtain ⟨u,hu,hu'⟩ := o.time_after ha
      (le_add_of_nonneg_right (by positivity : 0 ≤ o.amp o.a/(2*C)))
    have hg := o.kinetic_gain ha hz hu hc (by linarith : o.T u-o.T t = o.amp o.a/(2*C))
      fun x hx => by
        have hx' := ha.trans hx.1
        obtain ⟨v,hv,hv'⟩ := o.potential_rate hx' (hd x hx')
        refine ⟨v,hv,hv'.trans ?_⟩
        unfold C
        rw [mul_assoc (D*(D+1))]
        exact mul_le_mul_of_nonneg_left (hn x (ht.le.trans hx.1)) (by positivity)
    linarith only [hb', hg, hd _ (ha.trans hu), o.amp_le hb ht.le,
      show ε ≤ o.amp o.a * (o.amp o.a/(2*C)) from min_le_right ..]
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨x,hx,hx'⟩ : ∃ x, o.a ≤ x ∧ b < o.amp x := by
    by_contra! hn
    apply ub
    refine ⟨b, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
  filter_upwards [eventually_ge_atTop x] with y hy using hx'.le.trans (o.amp_le hx hy)

/-- Late dynamics on the actual zero section, with no assumption that
there is even one return, or that the two principal speeds have a gap. -/
theorem returns (A : ℝ) :
    ∃ z : ℕ → ℝ, A ≤ o.T (z 0) ∧ Tendsto (o.T ∘ z) atTop atTop ∧
      Tendsto (o.amp ∘ z) atTop atTop ∧
      ∀ i, o.Crossing (z i) (z (i+1)) ∧
        Result (o.h (z i)) (o.h (z (i+1))) |o.p (z i)| |o.p (z (i+1))| (o.amp (z i)) := by
  obtain ⟨b,hb,hT,hd⟩ := ((eventually_ge_atTop o.a).and
    ((o.T_atTop.eventually (eventually_ge_atTop A)).and
    (o.amplitude.eventually (eventually_ge_atTop 1)))).exists
  obtain ⟨t,ht,hz⟩ := o.zero_later hb
  obtain ⟨z,hz',h⟩ := sequence (hb.trans ht.le) hz
  have hm : StrictMono z := strictMono_nat_of_lt_succ fun i => (h i).ordered
  refine ⟨z, by rw [hz']; exact hT.trans (o.T_le hb ht.le),
    o.T_atTop.comp (sequence_atTop h), o.amplitude.comp (sequence_atTop h), fun i => ⟨h i, ?_⟩⟩
  apply (h i).bound
  have h0 := hm.monotone (Nat.zero_le i)
  rw [hz'] at h0
  exact hd.trans (o.amp_le hb (ht.le.trans h0))

end
end Tidal.Turn.Orbit
