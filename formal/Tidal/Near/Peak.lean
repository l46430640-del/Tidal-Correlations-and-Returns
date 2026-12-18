import Tidal.Near.Box

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

/-! Label a Taub passage by the strict maximum of the length of
the distinguished Killing field. The label can vary in a compact
subarc, independently of the initial data. -/

def pivot (a : Train) (j : ℕ) (θ : ℝ) := level a j (dir a j*(-offset θ))

def edgeAt (a : Train) (j : ℕ) (η : ℝ) := level a j (η*width a j)

structure Passage (a : Train) (j : ℕ) (θ C : ℝ) : Prop extends Wide a j C where
  away : sin θ ≠ 0
  inside : |offset θ| < width a j

namespace Passage
variable {a : Train} {j : ℕ} {θ C : ℝ} (p : Passage a j θ C)
include p

theorem edge {η : ℝ} (h : η = 1 ∨ η = -1) :
    Inner a j (edgeAt a j η) C ∧ coordinate a j (edgeAt a j η) = η*width a j := by
  have hh : |η*width a j| = width a j := by
    rcases h with rfl|rfl <;> simp [abs_of_pos p.pos]
  obtain ⟨ht,he⟩ := p.locate (v := η*width a j) (by linarith only [hh,p.pos])
  exact ⟨⟨p.toWide,ht,by rw [edgeAt,he,hh]⟩,he⟩

theorem focus :
    Inner a j (pivot a j θ) C ∧ ξ (a.o.s (pivot a j θ)) θ = 0 ∧
    edgeAt a j (-1) < pivot a j θ ∧ pivot a j θ < edgeAt a j 1 := by
  have hd := (orientation a j).1
  have hh : |dir a j*(-offset θ)| < width a j := by
    rcases hd with h|h <;> simpa [h] using p.inside
  have h0 : dir a j ≠ 0 := by rcases hd with h|h <;> simp [h]
  obtain ⟨ht,he⟩ := p.locate (v := dir a j*(-offset θ)) (by linarith only [hh,p.pos])
  obtain ⟨hu,hu'⟩ := p.edge (.inr rfl)
  obtain ⟨hv,hv'⟩ := p.edge (.inl rfl)
  have hξ : a.o.s (pivot a j θ) = -offset θ := mul_left_cancel₀ h0 he
  refine ⟨⟨p.toWide,ht,?_⟩,by rw [ξ,hξ,neg_add_cancel],
    ((increasing a j).lt_iff_lt hu.arc ht).mp ?_,((increasing a j).lt_iff_lt ht hv.arc).mp ?_⟩
  · rw [pivot,he]; exact hh.le
  · rw [hu',he,neg_one_mul]
    exact (abs_lt.mp hh).1
  rw [hv',he,one_mul]
  exact (abs_lt.mp hh).2

theorem unique (t : ℝ) (ht : t ∈ arc a j) :
    U a.o t θ^2 = 1/|sin θ| ↔ t = pivot a j θ := by
  obtain ⟨h,h0,_⟩ := p.focus
  rw [Taub.length_sq,(Taub.maximum p.away _).2]
  exact ⟨fun he => (increasing a j).injOn ht h.arc
    (congrArg (dir a j*·) (add_right_cancel (he.trans h0.symm))),fun he => he.symm ▸ h0⟩

theorem taub :
    let x := origin a j
    a.o.p (pivot a j θ) ≠ 0 ∧
      Transition (approx a j (pivot a j θ) θ) x.q x.k x.α x.β := by
  obtain ⟨h,h0,_⟩ := p.focus
  refine ⟨fun he => ?_,(sweep a j).toShape,(choices _ _).1,?_⟩
  · have hb := h.window.bounds.1
    rw [he,abs_zero,mul_zero] at hb
    exact (a.vpos _).not_ge hb
  exact (shifted p.away _).2.1.trans (by rw [h0,tanh_zero])

end Passage

variable {ι : Type} {l : Filter ι} {a : ι → Train} {j : ι → ℕ} {θ : ι → ℝ} {C δ : ℝ}

theorem passages (hc : ∀ᶠ i in l, Controlled (a i) C) (hj : ∀ᶠ i in l, 0 < j i)
    (hp : Tendsto (prev a j) l atTop) (hd : 0 < δ) (ha : ∀ᶠ i in l, δ ≤ |sin (θ i)|) :
    ∀ᶠ i in l, Passage (a i) (j i) (θ i) C := by
  filter_upwards [wide hc hj hp,ha,(width_top hp).eventually (eventually_gt_atTop (log (2/δ)))]
    with i hi hθ hw
  have h := abs_pos.mp (hd.trans_le hθ)
  refine ⟨hi,h,lt_of_le_of_lt ?_ hw⟩
  rw [← exp_le_exp,exp_log (by positivity),le_div_iff₀' hd]
  have hl := (Taub.shift h).1
  have hu : exp |offset (θ i)| ≤ 2*cosh (offset (θ i)) := by
    rw [← cosh_abs (offset (θ i)),cosh_eq]
    linarith only [exp_pos (-|offset (θ i)|)]
  exact (mul_le_mul hθ hu (exp_pos _).le (abs_nonneg _)).trans_eq (by linarith only [hl])

theorem taub_passage (hc : ∀ᶠ i in l, Controlled (a i) C) (hj : ∀ᶠ i in l, 0 < j i)
    (hp : Tendsto (prev a j) l atTop) (hd : 0 < δ) (ha : ∀ᶠ i in l, δ ≤ |sin (θ i)|)
    (c : ι → ℝ) {B : ℝ} (hb : 0 ≤ B) (p : List Dir) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, let t := pivot (a i) (j i) (θ i)
               let x := origin (a i) (j i)
               let m := approx (a i) (j i) t (θ i)
               Passage (a i) (j i) (θ i) C ∧
                 Transition m x.q x.k x.α x.β ∧ Near (chartAt (a i) (c i) t (θ i)) m B ε p := by
  have h := passages hc hj hp hd ha
  exact (h.and (smooth_window hp (h.mono fun _ hi => hi.focus.1) θ c hb p hε)).mono
    fun _ hi => ⟨hi.1,hi.1.taub.2,hi.2⟩

end
end Tidal.Zoom
