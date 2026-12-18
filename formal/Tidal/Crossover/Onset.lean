import Tidal.Crossover.Joint

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! Regard a delayed tail as a matching that drops the initial
delay on both sides. This costs only the number of skipped marks. -/

variable {N a : ℕ} {s : Finset ℕ} {x y : ℝ} {D : Set ℝ} {Y : ℝ → ℝ}

def skip (a : ℕ) (s : Finset ℕ) := s.image (fun i => i+a)

@[simp] theorem skip_card (a : ℕ) (s : Finset ℕ) : (skip a s).card = s.card :=
  Finset.card_image_of_injective _ fun _ _ he => Nat.add_right_cancel he

theorem skip_kept (hs : s ⊆ Finset.range N) (a : ℕ) : skip a s ⊆ Finset.range (N+a) := by
  intro i hi
  obtain ⟨i,he,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp (hs he)) a)

theorem skip_index (hs : s ⊆ Finset.range N) (a i : ℕ) :
    indices (N+a) (skip a s) i = indices N s i+a := by
  rw [indices]
  split
  next h =>
    have he : (fun j : Fin (skip a s).card => indices N s j+a) =
        (skip a s).orderEmbOfFin rfl := by
      apply Finset.orderEmbOfFin_unique
      · intro j
        have hh : j.val < s.card := by simpa using j.isLt
        exact Finset.mem_image.mpr ⟨indices N s j,by rw [indices,dif_pos hh]
                                                     exact s.orderEmbOfFin_mem rfl _,rfl⟩
      exact fun _ _ hij => Nat.add_lt_add_right (inc hs hij) _
    exact (congrFun he ⟨i,h⟩).symm
  next h =>
    rw [skip_card] at h ⊢
    rw [indices,dif_neg h]
    omega

def padded (u : Trial) (p : Pair) (a : ℕ) : Trial :=
  ⟨u.N+a,p,skip a u.s,skip a u.t,skip_kept u.left a,skip_kept u.right a,
    by rw [skip_card,skip_card,u.equi]⟩

theorem padded_cost (u : Trial) (p : Pair) (a : ℕ) :
    (padded u p a).holes = u.holes+a := by
  simp only [Trial.holes,padded,skip_card,Nat.cast_add]
  ring

theorem padded_labels {ι : Type*} (u : Trial) (p : Pair) (a : ℕ)
    (he : u.p = moves a a p) (W : (ℕ → Pair) → ι) :
    labels (padded u p a) W = labels u W := by
  funext i
  simp only [padded,labels,listed,skip_index u.left,skip_index u.right,he,moves_add]

theorem padded_uniform (u : Trial) (p : Pair) (a : ℕ) (he : u.p = moves a a p)
    {δ : ℝ} {j r : ℕ} (hr : r ≤ j) (ht : tol j ≤ δ)
    (hf : Fair j (padded u p a)) :
    Uniform r (record r) δ u := by
  have hh : (padded u p a).starts r = u.starts r := by simp [Trial.starts,padded]
  have hi := hf.words r hr
  simp only [Uniform,variation,observed,meanOn,padded_labels u p a he,hh] at hi
  exact ⟨hi.1,hi.2.1.trans ht,fun f h => (hi.2.2 f h).trans ht⟩

/-- Every sufficiently long prefix counted from the first different
bit has the product law on complete words. The window and the
deletions may be chosen after observing both records. -/
theorem Track.onset (h : Track x Y D) (r : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ η > 0, ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ u : Trial,
      u.p = shifted x (Y ε) (gap x (Y ε)) → K*log (m ε) ≤ u.N →
      u.holes ≤ η*u.N → Uniform r (record r) δ u := by
  obtain ⟨j,hj,hr⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hd).and
    (eventually_ge_atTop r)).exists
  obtain ⟨η,hη,B,hB,hb⟩ := h.blocks j
  obtain ⟨A,hA,ha⟩ := h.locate
  refine ⟨η/2,half_pos hη,2*B+1+(2*A+1)/(η/2),by positivity,?_⟩
  filter_upwards [hb,ha,h.base.logs.filter_mono (nhdsWithin_mono _ h.positive)] with ε hf hh hv u hu ht hm
  let k := depth x ε
  let a := gap x (Y ε)-k
  let p := shifted x (Y ε) k
  have he : u.p = moves a a p := by
    simp only [hu,p,shifted,moves_add,a,Nat.sub_add_cancel (show k ≤ gap x (Y ε) from hh.1.1)]
  have hl : 0 < log (m ε) := zero_lt_one.trans_le hv.1
  have bound (C : ℝ) (hC : 0 < C) : (span C k:ℝ) ≤ (2*C+1)*log (m ε) := by
    have hu := (span_bounds hC.le k).2
    unfold k at *
    linarith only [hu,hv.1,mul_le_mul_of_nonneg_left hv.2 hC.le]
  have hi : (a:ℝ) ≤ span A k := Nat.cast_le.mpr (Nat.sub_le_iff_le_add'.mpr hh.1.2)
  have hx : (a:ℝ) ≤ η/2*u.N := by
    have h₁ := hi.trans (bound A hA)
    have h₂ : (2*A+1)/(η/2)*log (m ε) ≤ u.N := by
      linarith only [ht,mul_nonneg (show 0 ≤ 2*B+1 by positivity) hl.le]
    rw [div_mul_eq_mul_div,div_le_iff₀ (half_pos hη)] at h₂
    linarith only [h₁,h₂]
  apply padded_uniform u p a he hr hj
  refine hf _ (Nat.cast_le (α := ℝ) |>.mp ?_) rfl ?_
  · change (span B k:ℝ) ≤ ((u.N+a:ℕ):ℝ)
    rw [Nat.cast_add]
    linarith only [ht,bound B hB,Nat.cast_nonneg (α := ℝ) a,
      show 0 < (2*A+1)/(η/2)*log (m ε) by positivity]
  rw [padded_cost]
  change _ ≤ η*((u.N+a:ℕ):ℝ)
  rw [Nat.cast_add]
  linarith only [hm,hx,show 0 ≤ η*a by positivity]

end
end Tidal.Crossover
