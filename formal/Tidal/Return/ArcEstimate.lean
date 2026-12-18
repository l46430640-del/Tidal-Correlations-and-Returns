import Tidal.Return.PhaseStep

namespace Tidal.Turn
noncomputable section
open Set

/-- d is the squared incoming amplitude, K = 2 + log(1+4d).
The positive scalar l controls both energy and speed errors. -/
def Result (H H' v w d : ℝ) : Prop :=
  let K := 2 + Real.log (1+4*d)
  let l := H' - H + (v+w)/2
  0 ≤ l ∧ 2*d*l ≤ K*v ∧
  |w - v*(1-phaseR H v)| ≤ 4*l ∧
  d*(phaseR H' w - kasner (phaseR H v))^2 ≤ 21*K ∧
  d*(|phaseR H' w - kasner (phaseR H v)| * (1-phaseR H' w*kasner (phaseR H v))) ≤ 21*K

theorem arc_estimate {P A C n F g : ℝ → ℝ} {a b v w d : ℝ}
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, StateAt P A C n F g t)
    (ha : A a = C a) (hb : A b = C b) (hp : P a = v) (hp' : P b = -w)
    (hv : 0 < v) (hw : 0 < w) (hd : 1 ≤ d) (hd' : 4*d*(A a)^2 = v^2) :
    Result (g a+v/2) (g b-w/2) v w d := by
  have ha0 := left_mem_Icc.mpr hab
  have hb0 := right_mem_Icc.mpr hab
  have k (t : ℝ) (ht : t ∈ Icc a b) := (h t ht).toArcAt
  have ea : energy P A C a = v^2 := by simp [energy, hp, ha]
  have eb : energy P A C b = w^2 := by simp [energy, hp', hb]
  have hi : 4*d*A a*C a ≤ energy P A C a := by rw [ea, ← ha, mul_assoc, ← sq, hd']
  have hwv : w ≤ v :=
    le_of_sq_le_sq (by rw [← eb, ← ea]; exact (energy_control k hi hb0).2) hv.le
  let l := g b - g a
  let K := 2 + Real.log (1+4*d)
  have hl : 0 ≤ l := by
    have mono : MonotoneOn g (Icc a b) := increasing fun t ht => ⟨_, (h t ht).hg, (h t ht).gpos⟩
    exact sub_nonneg.mpr (mono ha0 hb0 hab)
  have hl' : 2*d*l ≤ K*v := by
    have hK : 0 ≤ K := by
      unfold K
      linarith [Real.log_nonneg (show 1 ≤ 1+4*d by linarith)]
    have he := impulse_bound hab g
      (fun t ht => ⟨_, (h t ht).hg, sub_le_self _ (sq_nonneg _)⟩) k hd hi ha hb hp hp'
    change 4*d*l ≤ K*(v+w) at he
    linarith [mul_le_mul_of_nonneg_left hwv hK]
  have hepos (t : ℝ) (ht : t ∈ Icc a b) : 0 < energy P A C t := by
    have := (h t ht).apos
    have := (h t ht).cpos
    have hdpos : 0 < d := by linarith
    exact lt_of_lt_of_le (by positivity) (energy_control k hi ht).1
  have h₁ : v < 2*g a := by rw [← hp]; exact (h a ha0).small_n.1
  have h₂ : w < g b-w/2 := by
    have hc := (h b hb0).constraint
    rw [eb, hp'] at hc
    have hn := (h b hb0).npos
    apply lt_of_mul_lt_mul_left _ hn.le
    linarith [sq_nonneg (2*n b-w), sq_pos_of_pos (h b hb0).twist]
  have hia : invariant P A C n g a = (2*g a-v)*v^2 := by rw [invariant, ea, ha, hp]; ring
  have hib : invariant P A C n g b = (2*g a+2*l+w)*w^2 := by
    rw [invariant, eb, hb, hp']; unfold l; ring
  have hs := scalar_change hab h hepos
  rw [hia, hib] at hs
  have he := recover hw hwv h₁ hl hs
  have e1 : 2*g a/2 = g a := by ring
  have e2 : g a+l = g b := by unfold l; ring
  have hy := phase_bound hv h₁ hw (by rwa [e1, e2]) hl he
  rw [e1, e2] at hy
  rw [e1] at he
  unfold Result
  dsimp only
  rw [show g b-w/2-(g a+v/2)+(v+w)/2 = l by unfold l; ring]
  have scale (x : ℝ) (hx : v*x ≤ 42*l) : d*x ≤ 21*K := by
    apply le_of_mul_le_mul_left _ hv
    linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ d by linarith)]
  exact ⟨hl, hl', he, scale _ hy.1, scale _ hy.2⟩

end
end Tidal.Turn
