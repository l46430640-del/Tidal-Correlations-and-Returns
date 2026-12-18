import Tidal.Ranks.Calibration

open Set Filter Topology Real
namespace Tidal.Ranks
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! The broad band in the Letter is a two-phase test. Its two
Kasner windows are separated from the quoted endpoints by a
uniform margin, even when q tends to an endpoint of the band. -/

def Kasner (q : ℝ) := 27*(q*(1+q))^2/(4*(1+q*(1+q))^3)

theorem shape_decreases : StrictAntiOn Kasner (Ioi 1) := by
  intro x hx y hy he
  let u := x*(1+x)
  let v := y*(1+y)
  have hh : 1 < x := hx
  have ha : 2 < u := by unfold u; nlinarith
  have hb : u < v := by unfold u v; nlinarith
  have hp : 4 < u*v := by nlinarith
  have hk : 1 < (u-1)*(v-1) := by nlinarith
  have hc : 0 < u^2*v^2 - 3*u*v - (u+v) := by
    linarith [mul_pos (show 0 < u*v by linarith) (sub_pos.mpr hp)]
  change 27*v^2/(4*(1+v)^3) < 27*u^2/(4*(1+u)^3)
  have hu : 0 < u := by linarith
  have hv : 0 < v := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr hb) hc]

theorem margins {q : ℝ} (hq : q ∈ Icc (5/2:ℝ) 3) :
    Kasner q ∈ Icc (Kasner 3) (Kasner (5/2)) ∧
    Kasner (q-1) ∈ Icc (Kasner 2) (Kasner (3/2)) := by
  obtain ⟨ha,hb⟩ := hq
  have h := shape_decreases.antitoneOn
  have hp : q ∈ Ioi (1:ℝ) := by simp; linarith
  have ht : q-1 ∈ Ioi (1:ℝ) := by simp; linarith
  exact ⟨⟨h hp (by norm_num) hb,h (by norm_num) hp ha⟩,
    ⟨h ht (by norm_num) (by linarith),h (by norm_num) ht (by linarith)⟩⟩

theorem bands {q a b : ℝ} (hq : q ∈ Icc (5/2:ℝ) 3) (ha : |a-Kasner q| ≤ 1/1000)
    (hb : |b-Kasner (q-1)| ≤ 1/1000) :
    a ∈ Ioo (44/100:ℝ) (56/100) ∧ b ∈ Ioo (70/100:ℝ) (89/100) := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := margins hq
  have h5 := abs_le.mp ha
  have h6 := abs_le.mp hb
  norm_num [Kasner] at h1 h2 h3 h4 h5 h6
  constructor <;> constructor <;> linarith

def contains (x : ℝ) := ∃ j : ℕ, 0 < j ∧ j ≤ digit x 0 ∧
  (j:ℝ)+gaussMap x ∈ Ioo (5/2:ℝ) 3

theorem contains_iff {x : ℝ} (hx : Point x) : contains x ↔ x ∈ marked := by
  obtain ⟨_,⟨ha,hb⟩,_⟩ := digit_decomp hx
  constructor
  · rintro ⟨j,_,hj,h1,h2⟩
    have hu : j < 3 := by exact_mod_cast (show (j:ℝ) < 3 by linarith)
    have hl : 1 < j := by exact_mod_cast (show (1:ℝ) < j by linarith)
    have : j = 2 := by omega
    subst j
    exact ⟨hj,by push_cast at h1; linarith,hb⟩
  rintro ⟨h,h1,h2⟩
  exact ⟨2,by decide,h,by push_cast; linarith,by push_cast; linarith⟩

variable {p : Pair} {X Y Z : ℕ → ℝ} {s t : Alignment} {k : ℕ}

/-- The two measured records in the original spacetime may have
different errors. The perturbed record need only approach its own
sequence of phases. -/
theorem change (hp : Resolved p) (hx : Follows p.1 X) (hy : Follows p.1 Y)
    (hz : Follows p.2 Z) (hs : Matching s t) (A : Pattern k) :
    Tendsto (average (occurs A A) X Y s s) atTop (𝓝 A.prob) ∧
    Tendsto (average (occurs A A) X Z s t) atTop (𝓝 (A.prob^2)) := by
  rw [sq]
  exact ⟨hp.same hx hy ⟨hs.left,hs.left,fun _ => rfl,hs.few⟩ A,hp.both hx hz hs A A⟩

theorem extreme (hp : Resolved p) (hx : Follows p.1 X) (hy : Follows p.1 Y)
    (hz : Follows p.2 Z) (hs : Matching s t) {u : ℝ} (hu : 1 < u) :
    let A := excursion hu
    Tendsto (average (occurs A A) X Y s s) atTop (𝓝 (tail u)) ∧
    Tendsto (average (occurs A A) X Z s t) atTop (𝓝 (tail u ^ 2)) := by
  simpa only [excursion_prob] using change hp hx hy hz hs (excursion hu)

theorem marked_eras (hp : Resolved p) (hx : Follows p.1 X) (hy : Follows p.1 Y)
    (hz : Follows p.2 Z) (hs : Matching s t) :
    Tendsto (average (occurs strong strong) X Y s s) atTop (𝓝 share) ∧
    Tendsto (average (occurs strong strong) X Z s t) atTop (𝓝 (share ^ 2)) := by
  simpa only [strong_prob] using change hp hx hy hz hs strong

end
end Tidal.Ranks
