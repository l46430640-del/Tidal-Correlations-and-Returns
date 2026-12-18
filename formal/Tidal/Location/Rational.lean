import Tidal.Location.Moduli

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! Every positive rational test on q is stable. A rational value
in the residue field would give one with smaller numerator after
one more sweep. No extra exclusion of rational levels is needed. -/

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
  {x y : Core s.K}

theorem Anchor.step (e : Epoch s a j C) (m : Anchor s a j x)
    (p : Anchor s a (fun i => j i+1) y) :
    x.q = 1+y.q ∨ x.q = 1+1/y.q := by
  have hf := m.shadow e
  have hg := p.shadow e.next
  rcases s.u.em (fun i => (a i).r (j i) ≤ 1/2) with h|h
  · refine .inl (hf.eq ((Read.one s).add hg) ?_)
    filter_upwards [h,e.control] with i hi hc
    exact (hc.late.regular.reciprocal (j i)).trans (by rw [if_pos hi])
  refine .inr (hf.eq ((Read.one s).add ((Read.one s).div hg
    (zero_lt_one.trans p.sweep.ordered).ne')) ?_)
  filter_upwards [h,e.control] with i hi hc
  exact (hc.late.regular.reciprocal (j i)).trans (by rw [if_neg hi]; simp [q])

theorem Anchor.avoids (e : Epoch s a j C) (m : Anchor s a j x)
    (N D : ℕ) (hd : 0 < D) : x.q ≠ (N:s.K)/D := by
  induction N using Nat.strong_induction_on generalizing x j D with
  | h N ih =>
    intro h
    have hd' : 0 < (D:s.K) := by exact_mod_cast hd
    have hn : (D:s.K) < N := (one_lt_div hd').mp (h ▸ m.sweep.ordered)
    have hn' : D < N := by exact_mod_cast hn
    have hnd : 0 < (N:s.K)-D := sub_pos.mpr hn
    obtain ⟨y,p⟩ := e.next.base
    rcases m.step e p with hq|hq
    · apply ih (N-D) (by omega) e.next p D hd
      rw [Nat.cast_sub hn'.le,sub_div,div_self hd'.ne',← h,hq]
      ring
    apply ih D hn' e.next p (N-D) (by omega)
    have hy : 0 < y.q := zero_lt_one.trans p.sweep.ordered
    rw [Nat.cast_sub hn'.le,eq_div_iff hnd.ne']
    rw [hq] at h
    field_simp at h
    linear_combination -h

def SameSide (a b q : ℝ) := (a < q ∧ b < q) ∨ (q < a ∧ q < b)

theorem SameSide.left {a b q : ℝ} (h : SameSide a b q) : a < q ↔ b < q :=
  h.elim (fun e => iff_of_true e.1 e.2) (fun e => iff_of_false e.1.not_gt e.2.not_gt)

theorem SameSide.right {a b q : ℝ} (h : SameSide a b q) : q < a ↔ q < b :=
  h.elim (fun e => iff_of_false e.1.not_gt e.2.not_gt) (fun e => iff_of_true e.1 e.2)

theorem Anchor.agree (e : Epoch s a j C) (m : Anchor s a j x) {f : ι → ℝ}
    (hf : Read s f x.q) (N D : ℕ) (hd : 0 < D) :
    ∀ᶠ i in s.u, SameSide (f i) (Shadow.q (a i).r (j i)) (N/D) := by
  have hr := (Read.nat s N).div (Read.nat s D) (by exact_mod_cast hd.ne' : (D:s.K) ≠ 0)
  rcases (m.avoids e N D hd).lt_or_gt with h|h
  · exact ((hf.lt hr h).and ((m.shadow e).lt hr h)).mono fun _ hi => .inl hi
  exact ((hr.lt hf h).and (hr.lt (m.shadow e) h)).mono fun _ hi => .inr hi

theorem rational (C : ℝ) {δ : ℝ} (hp : 0 < δ) (N D : ℕ) (hd : 0 < D) :
    ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) →
      SameSide w.q (Shadow.q w.a.r w.j) (N/D) ∧
      (event w.pose → SameSide (Spectral.recover (S w.pose)) (Shadow.q w.a.r w.j) (N/D)) := by
  apply scan_late
  apply ultra
  intro u hu
  have e := scan_prior hu
  obtain ⟨x,m⟩ := (now e).base
  refine (m.agree (now e) m.read_q N D hd).and (Ultrafilter.eventually_imp.mpr fun he => ?_)
  obtain ⟨_,_,p⟩ := view (t := Scan.t) (θ := Scan.θ) e m (.of_forall Scan.arc)
    hp (.of_forall Scan.clear)
  exact m.agree (now e) (p.recover he) N D hd

theorem distinguish (C : ℝ) {δ : ℝ} (hp : 0 < δ) :
    ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) →
      (w.q ∈ Ioo (5/2:ℝ) 3 ↔ Shadow.q w.a.r w.j ∈ Ioo (5/2:ℝ) 3) ∧
      (event w.pose → (Spectral.recover (S w.pose) ∈ Ioo (5/2:ℝ) 3 ↔
        Shadow.q w.a.r w.j ∈ Ioo (5/2:ℝ) 3)) := by
  obtain ⟨L,hL⟩ := rational C hp 5 2 (by decide)
  obtain ⟨R,hR⟩ := rational C hp 3 1 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at hL hR
  refine ⟨max L R,fun w hh => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
  obtain ⟨p,q⟩ := hL w h₁
  obtain ⟨r,s⟩ := hR w h₂
  exact ⟨and_congr p.right r.left, fun he => and_congr (q he).right (s he).left⟩

end
end Tidal.Pulse
