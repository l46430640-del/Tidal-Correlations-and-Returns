import Tidal.Prescription.Lusin

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prescription
noncomputable section
open scoped NNReal

open Real Mosaic
open scoped ENNReal
variable {P x y z κ θ ε w r d : ℝ} {f : ℝ → ℝ} {S U K J : Set ℝ} {e : ℝ≥0∞}
  {N : ℕ} {i j : Fin N}

def left (w : ℝ) (i : Fin N) := i.val*w
def right (w : ℝ) (i : Fin N) := (i.val+1 : ℝ)*w
def tile (w : ℝ) (i : Fin N) := Icc (left w i) (right w i)
def core (w r : ℝ) (i : Fin N) := Icc (left w i+9*r) (right w i-9*r)
def edges (w : ℝ) (N : ℕ) := range (left (N := N) w) ∪ range (right (N := N) w)

theorem narrow (hp : 0 < P) (hd : 0 < d) : ∃ (N : ℕ) (w : ℝ), 0 < w ∧ w < d ∧ N*w = P := by
  obtain ⟨N,hN⟩ := exists_nat_gt (P/d)
  have hn := (div_pos hp hd).trans hN
  exact ⟨N,P/N,by positivity,(div_lt_iff₀' hn).mpr ((div_lt_iff₀ hd).mp hN),
    mul_div_cancel₀ _ hn.ne'⟩

theorem right_eq (w : ℝ) (i : Fin N) : right w i = left w i+w := by
  unfold right left; ring

theorem covers (hw : 0 < w) (hn : N*w = P) (hx : x ∈ Ico 0 P) :
    ∃ i : Fin N, x ∈ tile w i := by
  have hh := div_nonneg hx.1 hw.le
  let i : Fin N := ⟨⌊x/w⌋₊,(Nat.floor_lt hh).mpr ((div_lt_iff₀ hw).mpr (hn ▸ hx.2))⟩
  exact ⟨i,(le_div_iff₀ hw).mp (Nat.floor_le hh),
    ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (x/w))).le⟩

theorem spread (hw : 0 < w) (h : i < j) : right w i ≤ left w j :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val+1 ≤ j.val from h)) hw.le

theorem close (hx : x ∈ tile w i) (hy : y ∈ tile w i) : dist x y ≤ w := by
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,right_eq w i]

theorem room (hp : 0 < P) (hw : 0 < w) (hn : N*w = P) (hr : 0 < r) (ht : 10*r < w)
    {ι : Type} (c : ι → Fin N) (hc : Function.Injective c) :
    Room P r (fun i => left w (c i)+5*r) (fun i => right w (c i)-5*r) := by
  refine ⟨hp,hr.le,fun i => by linarith only [ht,right_eq w (c i)],?_,?_⟩
  · intro i x hx
    have h₀ : 0 ≤ left w (c i) := by unfold left; positivity
    have h₁ : right w (c i) ≤ N*w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (c i).isLt) hw.le
    exact ⟨by linarith only [hx.1,h₀,hr],by linarith only [hx.2,h₁,hn,hr]⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases (hc.ne hij).lt_or_gt with h|h
  · linarith only [hi.2,hj.1,spread hw h,hr]
  linarith only [hj.2,hi.1,spread hw h,hr]

theorem margin (hp : 0 < w) (hn : N*w = P) (hk : IsCompact K) (hsub : K ⊆ Ico 0 P)
    (he : e ≠ 0) :
    ∃ L ⊆ K, IsCompact L ∧ volume (K \ L) ≤ e ∧ ∃ r > (0:ℝ), 10*r < w ∧
      ∀ x ∈ L, ∃ i : Fin N, x ∈ core w r i := by
  have hD : (edges w N).Finite := (finite_range _).union (finite_range _)
  obtain ⟨L,hL,hl,hv⟩ := (hk.measurableSet.diff hD.measurableSet).exists_isCompact_sdiff_lt
    ((measure_mono sdiff_subset).trans_lt (hk.measure_lt_top (μ := volume))).ne (ENNReal.half_pos he).ne'
  obtain ⟨b,hb,hu⟩ := hl.exists_cthickening_subset_open hD.isClosed.isOpen_compl
    (show L ⊆ (edges w N)ᶜ from fun _ hx => (hL hx).2)
  obtain ⟨r,hr,hd⟩ := exists_between (show (0:ℝ) < min b w/10 by positivity)
  rw [lt_div_iff₀ (by norm_num),lt_min_iff] at hd
  refine ⟨L,hL.trans sdiff_subset,hl,smaller ?_ hv.le,r,hr,by linarith only [hd.2],?_⟩
  · exact (measure_mono (t := edges w N) (fun _ hx =>
      of_not_not fun hh => hx.2 ⟨hx.1,hh⟩)).trans ((hD.countable.measure_zero _).trans_le bot_le)
  intro x hx
  obtain ⟨i,hi⟩ := covers hp hn (hsub (hL hx).1)
  have hs (y) (hy : y ∈ edges w N) : b < |y-x| := by
    rw [← Real.dist_eq]
    exact lt_of_not_ge fun he' => hu (closedBall_subset_cthickening hx b (mem_closedBall.mpr he')) hy
  have h₁ := hs _ (Or.inl ⟨i,rfl⟩ : left w i ∈ edges w N)
  have h₂ := hs _ (Or.inr ⟨i,rfl⟩ : right w i ∈ edges w N)
  rw [abs_of_nonpos (sub_nonpos.mpr hi.1)] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hi.2)] at h₂
  exact ⟨i,by linarith only [h₁,hd.1,hr],by linarith only [h₂,hd.1,hr]⟩

end
end Tidal.Prescription
