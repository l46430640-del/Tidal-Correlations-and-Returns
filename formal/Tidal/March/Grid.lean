import Tidal.March.Consistency

open Set Filter Topology Real
namespace Tidal.March
noncomputable section
open scoped Classical ContDiff
open Stability

/-! Take all spatial jets along one ultrafilter of positive steps.
No diagonal subsequence or regularity of the interpolants is required. -/

abbrev mesh : Filter ℝ := ↑(Ultrafilter.of (𝓝[>] (0:ℝ)))

theorem mesh_pos : ∀ᶠ h in mesh, 0 < h :=
  (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).filter_mono (Ultrafilter.of_le _)

theorem mesh_zero : Tendsto (fun h => h) mesh (𝓝 0) :=
  tendsto_id.mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)

def count (h t : ℝ) := ⌊|t| / h⌋₊

variable {ι : Type} [Fintype ι] {E : Law ι} {f : Row ι}
  {k : ℕ} {B M h L τ P δ t a : ℝ}

theorem count_le (hh : 0 < h) (ha : |a| = 1) (ht : |t| ≤ δ) :
    count h t * |a*h| ≤ δ := by
  rw [abs_mul,ha,one_mul,abs_of_pos hh]
  exact ((le_div_iff₀ hh).mp (Nat.floor_le (by positivity : 0 ≤ |t| / h))).trans ht

theorem rounded (t : ℝ) : Tendsto (fun h => count h t * h) mesh (𝓝 |t|) := by
  have hd : Tendsto (fun h : ℝ => |t|-h) mesh (𝓝 |t|) := by
    simpa using (tendsto_const_nhds (x := |t|)).sub mesh_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd tendsto_const_nhds
  · filter_upwards [mesh_pos] with h hh
    have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (|t| / h))
    dsimp [count]
    linarith
  filter_upwards [mesh_pos] with h hh
  exact (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))

def orient (t : ℝ) : ℝ := if t < 0 then -1 else 1

structure Side (a t : ℝ) : Prop where
  unit : |a| = 1
  eq : a*|t| = t

theorem sameSide (t : ℝ) : Side (orient t) t := by
  unfold orient
  split
  · exact ⟨by norm_num,by rw [neg_one_mul,abs_of_neg (by assumption),neg_neg]⟩
  · exact ⟨abs_one,by rw [one_mul,abs_of_nonneg (by linarith)]⟩

def line (E : Law ι) (L : ℝ) (f : Row ι) (a t h : ℝ) :=
  rows E L (a*h) f (count h t)

def profile (E : Law ι) (L : ℝ) (f : Row ι) (k : ℕ) (p : ℝ × ℝ) :=
  limUnder mesh fun h => iteratedDeriv k (line E L f (orient p.1) p.1 h) p.2

theorem row_eq (ha : Side a t) (h : ℝ) :
    line E L f a t h = line E L f (orient t) t h := by
  by_cases ht : t = 0
  · simp [line,count,ht,rows]
  rw [mul_right_cancel₀ (abs_ne_zero.mpr ht) (ha.eq.trans (sameSide t).eq.symm)]

theorem trace_pos (ha : Side a t) (hh : 0 < h) : a*h ≠ 0 :=
  mul_ne_zero (abs_ne_zero.mp (by rw [ha.unit]; norm_num)) hh.ne'

theorem reading (c : Courant E B L δ) (s : Start f B P) (ha : Side a t)
    (ht : |t| ≤ δ) (k : ℕ) (x : ℝ) :
    Tendsto (fun h => iteratedDeriv k (line E L f a t h) x) mesh (𝓝 (profile E L f k (t,x))) := by
  obtain ⟨M,hM,hm⟩ := all_orders c s k
  let g h := iteratedDeriv k (line E L f a t h) x
  have hb : ↑(Ultrafilter.map g (Ultrafilter.of (𝓝[>] (0:ℝ)))) ≤ 𝓟 (Metric.closedBall (0:Vec ι) M) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    change ∀ᶠ h in mesh, g h ∈ Metric.closedBall 0 M
    filter_upwards [mesh_pos] with h hh
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hm (trace_pos ha hh) _ (count_le hh ha.unit ht) k le_rfl x
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hb
  have hd : Tendsto g mesh (𝓝 y) := by rwa [Ultrafilter.coe_map] at hy
  dsimp only [profile]
  rw [← show line E L f a t = line E L f (orient t) t from funext (row_eq ha)]
  change Tendsto g mesh (𝓝 (limUnder mesh g))
  rwa [hd.limUnder_eq]

theorem reading_sec (c : Courant E B L δ) (s : Start f B P) (ha : Side a t)
    (ht : |t| ≤ δ) (k : ℕ) (x : ℝ) (r : ℝ → ℝ)
    (hr : Tendsto r mesh (𝓝 0)) (hr' : ∀ᶠ h in mesh, r h ≠ 0) :
    Tendsto (fun h => iteratedDeriv k (sec (r h) (line E L f a t h)) x)
      mesh (𝓝 (profile E L f (k+1) (t,x))) := by
  obtain ⟨M,_,hm⟩ := all_orders c s (k+2)
  apply (reading c s ha ht (k+1) x).congr_dist
  have hz : Tendsto (fun h => M*|r h|) mesh (𝓝 0) := by simpa using hr.abs.const_mul M
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hz
  filter_upwards [mesh_pos,hr'] with h hh hrh
  rw [dist_comm,dist_eq_norm]
  exact sec_error (rows_smooth s.smooth _) (hm (trace_pos ha hh) _
    (count_le hh ha.unit ht) (k+2) le_rfl) x hrh

def flux (E : Law ι) (L : ℝ) (u : ℕ → ℝ × ℝ → Vec ι) (k : ℕ) (p : ℝ × ℝ) :=
  lift (combine E L) k fun i => (u i.val p,u (i.val+1) p,u (i.val+1) p)

theorem reading_rate (c : Courant E B L δ) (s : Start f B P) (ha : Side a t)
    (ht : |t| ≤ δ) (k : ℕ) (x : ℝ) :
    Tendsto (fun h => iteratedDeriv k (rate E (a*h*L) L (line E L f a t h)) x)
      mesh (𝓝 (flux E L (profile E L f) k (t,x))) := by
  have hz : Tendsto (fun h => a*h*L) mesh (𝓝 0) :=
    by simpa using (mesh_zero.const_mul a).mul_const L
  have hh : ∀ᶠ h in mesh, a*h*L ≠ 0 := mesh_pos.mono fun _ hh =>
    mul_ne_zero (trace_pos ha hh) c.width.ne'
  have hf (h : ℝ) : ContDiff ℝ ∞ (line E L f a t h) := rows_smooth s.smooth _
  simp only [rate_lift (hf _),flux]
  apply (lift_smooth (combine_smooth E L) k).continuous.continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [list,samples_eq (hf _)]
  exact (reading c s ha ht i.val x).prodMk_nhds
    ((reading_sec c s ha ht i.val x _ hz hh).prodMk_nhds
      (reading_sec c s ha ht i.val x (fun h => -(a*h*L)) (by simpa using hz.neg)
        (hh.mono fun _ h => neg_ne_zero.mpr h)))

theorem time_estimate (c : Courant E B L δ) (s : Start f B P) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t y a : ℝ}, Side a t → Side a y → |t| ≤ δ → |y| ≤ δ →
      ∀ x, ‖profile E L f k (y,x) - profile E L f k (t,x) -
        (y-t) • flux E L (profile E L f) k (t,x)‖ ≤ C*(y-t)^2 := by
  obtain ⟨C,hC,h⟩ := temporal c s k
  refine ⟨C,hC,fun {t y a} ha hb ht hy x => ?_⟩
  have hf : Tendsto (fun r => ((count r y:ℝ)-count r t)*(a*r)) mesh (𝓝 (y-t)) := by
    have hd := ((rounded y).sub (rounded t)).const_mul a
    rw [mul_sub,hb.eq,ha.eq] at hd
    exact hd.congr' (Eventually.of_forall fun r => by dsimp; ring)
  apply le_of_tendsto_of_tendsto
    (((reading c s hb hy k x).sub (reading c s ha ht k x)).sub
      (hf.smul (reading_rate c s ha ht k x))).norm ((hf.pow 2).const_mul C)
  filter_upwards [mesh_pos] with r hr
  exact h (trace_pos ha hr) (count_le hr ha.unit hy) (count_le hr ha.unit ht) x

theorem space_estimate (c : Courant E B L δ) (s : Start f B P) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {t : ℝ}, |t| ≤ δ → ∀ x y,
      ‖profile E L f k (t,y) - profile E L f k (t,x) -
        (y-x) • profile E L f (k+1) (t,x)‖ ≤ M*(y-x)^2 := by
  obtain ⟨M,hM,h⟩ := all_orders c s (k+2)
  refine ⟨M,by linarith,fun {t} ht x y => ?_⟩
  have ha := sameSide t
  apply le_of_tendsto (((reading c s ha ht k y).sub (reading c s ha ht k x)).sub
    ((reading c s ha ht (k+1) x).const_smul (y-x))).norm
  filter_upwards [mesh_pos] with r hr
  rw [← sq_abs (y-x),sq,← mul_assoc]
  exact taylor (rows_smooth s.smooth _) (h (trace_pos ha hr) _ (count_le hr ha.unit ht)
    (k+2) le_rfl) x y

end
end Tidal.March
