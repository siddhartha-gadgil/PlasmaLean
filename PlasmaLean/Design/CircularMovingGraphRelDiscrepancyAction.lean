/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySample
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompareLimit
public import PlasmaLean.Design.CircularMovingGraphRelCapTransportKick

/-! # Weak-star compactness of bounded discrepancies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

namespace Discrepancy

variable {X : Type} [MeasurableSpace X] {σ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} {C : ℝ}

theorem Weak.vary (h : Weak σ f g) (a : ∀ n, Measurable (f n))
    (b : ∀ n, ∀ᵐ x ∂σ, ‖f n x‖ ≤ C)
    {W : ℕ → X → ℝ} {w : X → ℝ} (iw : Integrable w σ)
    (iW : ∀ n, Integrable (W n) σ)
    (e : Tendsto (fun n => ∫ x, ‖W n x - w x‖ ∂σ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, W n x * f n x ∂σ) atTop (𝓝 (∫ x, w x * g x ∂σ)) := by
  refine (h w iw).congr_dist ?_
  have t := e.mul_const C
  rw [zero_mul] at t
  refine squeeze_zero (fun _ => dist_nonneg) ?_ t
  intro n
  rw [dist_comm,dist_eq_norm_sub,← integral_sub ((iW n).mul_bdd
    (a n).aestronglyMeasurable (b n)) (iw.mul_bdd (a n).aestronglyMeasurable (b n)),
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le (((iW n).sub iw).norm.mul_const _)
  filter_upwards [b n] with x l
  simp only [Pi.sub_apply,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left l (norm_nonneg _)

open Average (Spacetime)
open Transport

variable {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {φ : Weight} {δ : ℕ → ℝ} {K : Set Spacetime} {L : ℝ}
    {μ : Measure Spacetime} [IsFiniteMeasure μ]

def test (φ : Weight) (i : Fin 6) (y : XP) := φ i (y.1.fst,y.1.snd,y.2)

theorem jump_major (c : ∀ i, ContDiff ℝ 2 (φ i)) (k : IsCompact K)
    (a : ∀ᵐ x ∂μ, x ∈ K) (b : Sample.Singular L rate)
    (pd : ∀ n, 0 < δ n) (i : Fin 6) :
    ∃ B : XP → ℝ, Integrable B (μ.prod (Average.ν L)) ∧
      ∀ᵐ y ∂μ.prod (Average.ν L), (∀ n, ‖test (jumpWeight rate (δ n) φ) i y‖ ≤ B y) ∧
        0 ≤ rate i ‖y.2‖ := by
  obtain ⟨M,_,hm⟩ := b i
  obtain ⟨N,pn,u⟩ := Sample.param_op (Sample.slice_smooth c i) k L
  have sub : closedBall (0:Space) L ⊆ ball 0 (L+1) :=
    closedBall_subset_ball (by linarith)
  refine ⟨_,((AngleTest.majorant (L+1) (N*M)).mono_set sub).comp_snd μ,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_closedBall (x:=(0:Space)) (ε:=L))),
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_of_ae (show ∀ᵐ v : Space, v ≠ 0 by simp [ae_iff]))] with y h j z
  obtain ⟨r,v⟩ := hm _ (sub j) z
  have q := norm_pos_iff.mpr z
  refine ⟨fun n => ?_,r⟩
  rw [Real.norm_eq_abs]
  refine (u _ h _ (mem_closedBall_zero_iff.mp j) _ _ r (pd n)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v pn) q.le).trans_eq
    (by field_simp)

theorem jump_strong (c : ∀ i, ContDiff ℝ 2 (φ i)) (s : ∀ i, HasCompactSupport (φ i))
    (k : IsCompact K) (a : ∀ᵐ x ∂μ, x ∈ K) (b : Sample.Singular L rate)
    (h : ∀ i, Measurable (rate i))
    (pd : ∀ n, 0 < δ n) (t : Tendsto δ atTop (𝓝[>] 0)) (i : Fin 6) :
    let J := fun n => test (jumpWeight rate (δ n) φ) i
    let H := test (lapWeight rate φ) i
    (∀ n, Integrable (J n) (μ.prod (Average.ν L))) ∧ Integrable H (μ.prod (Average.ν L)) ∧
    Tendsto (fun n => ∫ x, ‖J n x - H x‖ ∂μ.prod (Average.ν L)) atTop (𝓝 0) := by
  intro J H
  obtain ⟨B,ib,bb⟩ := jump_major c k a b pd i
  have mj (n) : AEStronglyMeasurable (J n) (μ.prod (Average.ν L)) :=
    ((Sample.rot_meas (φ:=φ) ⟨fun j => (c j).continuous,s⟩ h (δ n)).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      (f:=fun y : XP => (y.1,i,y.2))).aestronglyMeasurable
  have l : ∀ᵐ x ∂μ.prod (Average.ν L), Tendsto (fun n => J n x) atTop (𝓝 (H x)) := by
    filter_upwards [bb] with y hy
    exact (AngleTest.pointwise (Sample.cslot (Sample.slice_smooth c i) y.1) y.2 hy.2).comp t
  have mh := aestronglyMeasurable_of_tendsto_ae atTop mj l
  have bh : ∀ᵐ x ∂μ.prod (Average.ν L), ‖H x‖ ≤ B x := by
    filter_upwards [bb,l] with y hy ly
    exact le_of_tendsto' ly.norm hy.1
  refine ⟨fun n => ib.mono' (mj n) (bb.mono fun _ j => j.1 n),ib.mono' mh bh,?_⟩
  have e : Tendsto (fun n => ∫ x, ‖J n x - H x‖ ∂μ.prod (Average.ν L)) atTop
      (𝓝 (∫ _x, (0:ℝ) ∂μ.prod (Average.ν L))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((mj n).sub mh).norm) (ib.add ib) ?_ ?_
    · intro n
      filter_upwards [bb,bh] with y hy e
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hy.1 n) e)
    filter_upwards [l] with y ly
    simpa using (ly.sub_const (H y)).norm
  simpa using e

def drift (m q : Fin 6 → ℝ) (φ : Weight) (i : Fin 6) (U : Spacetime → Values) (y : XP) :=
  streaming m q φ y.1.fst y.1.snd (U y.1) (i,y.2)

variable {U : ℕ → Spacetime → Values} {V : Spacetime → Values}

theorem drift_int (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (c : ∀ i, ContDiff ℝ 2 (φ i)) (s : ∀ i, HasCompactSupport (φ i))
    (i : Fin 6) (v : Integrable V μ) :
    Integrable (drift m q φ i V) (μ.prod (Average.ν L)) := by
  let : IsFiniteMeasure (Average.ν L) := ⟨by simp [Average.ν]; finiteness⟩
  obtain ⟨D,e⟩ := streaming_growth pm q (fun j => (c j).of_le (by norm_num)) s
  have j := v.comp_fst (Average.ν L)
  apply Integrable.mono' (((integrable_const (1:ℝ)).add j.norm).const_mul D)
  · have k : Continuous (fun y : XP => fderiv ℝ (φ i) (y.1.fst,y.1.snd,y.2)) :=
      ((c i).continuous_fderiv (by norm_num)).comp
        ((((WithLp.continuous_fst 2 ℝ Space).comp continuous_fst).prodMk
          (((WithLp.continuous_snd 2 ℝ Space).comp continuous_fst).prodMk continuous_snd)))
    have b : Continuous (fun y : XP => ((1:ℝ),Average.V (m i) y.2,(0:Space))) :=
      continuous_const.prodMk (((Average.V_smooth (pm i)).continuous.comp
        continuous_snd).prodMk continuous_const)
    have l : Continuous (fun z : XP × Values => streaming m q φ z.1.1.fst z.1.1.snd z.2 (i,z.1.2)) :=
      (k.comp continuous_fst).clm_apply ((b.comp continuous_fst).add
        (((kick_cont (pm i) (q i)).comp (continuous_snd.comp continuous_fst)).clm_apply continuous_snd))
    exact l.comp_aestronglyMeasurable (f:=fun y : XP => (y,V y.1))
      (aestronglyMeasurable_id.prodMk j.aestronglyMeasurable)
  exact ae_of_all _ fun y => (e _).size _ _ _

theorem drift_strong (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (c : ∀ i, ContDiff ℝ 2 (φ i)) (s : ∀ i, HasCompactSupport (φ i))
    (i : Fin 6) (u : ∀ n, Integrable (U n) μ) (v : Integrable V μ)
    (e : Tendsto (fun n => ∫ x, ‖U n x - V x‖ ∂μ) atTop (𝓝 0)) (L : ℝ) :
    Tendsto (fun n => ∫ y, ‖drift m q φ i (U n) y - drift m q φ i V y‖
      ∂μ.prod (Average.ν L)) atTop (𝓝 0) := by
  let : IsFiniteMeasure (Average.ν L) := ⟨by simp [Average.ν]; finiteness⟩
  obtain ⟨D,h⟩ := streaming_growth pm q (fun j => (c j).of_le (by norm_num)) s
  have t := (e.const_mul ((Average.ν L).real univ)).const_mul D
  simp only [mul_zero] at t
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ t
  intro n
  rw [← smul_eq_mul ((Average.ν L).real univ),← integral_fun_fst (ν:=Average.ν L) (μ:=μ)
    (fun x => ‖U n x - V x‖),← integral_const_mul]
  exact integral_mono (((drift_int pm q c s i (u n)).sub (drift_int pm q c s i v)).norm)
    ((((u n).sub v).norm.comp_fst _).const_mul D) (fun y => (h _).diff _ _ _ _)

theorem Weak.action {D : ℕ → XP → ℝ} {M : XP → ℝ}
    (w : Weak (μ.prod (Average.ν L)) D M)
    (md : ∀ n, Measurable (D n)) (bd : ∀ n, ∀ᵐ y ∂μ.prod (Average.ν L), ‖D n y‖ ≤ C)
    (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (c : ∀ i, ContDiff ℝ 2 (φ i)) (s : ∀ i, HasCompactSupport (φ i))
    (k : IsCompact K) (a : ∀ᵐ x ∂μ, x ∈ K) (b : Sample.Singular L rate)
    (h : ∀ i, Measurable (rate i))
    (pd : ∀ n, 0 < δ n) (t : Tendsto δ atTop (𝓝[>] 0)) (i : Fin 6)
    (u : ∀ n, Integrable (U n) μ) (v : Integrable V μ)
    (e : Tendsto (fun n => ∫ x, ‖U n x - V x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, (drift m q φ i (U n) y + test (jumpWeight rate (δ n) φ) i y) * D n y
      ∂μ.prod (Average.ν L)) atTop
      (𝓝 (∫ y, (drift m q φ i V y + test (lapWeight rate φ) i y) * M y ∂μ.prod (Average.ν L))) := by
  obtain ⟨ij,il,l⟩ := jump_strong c s k a b h pd t i
  have a₁ (n) := drift_int (L:=L) pm q c s i (u n)
  have a₂ := drift_int (L:=L) pm q c s i v
  refine w.vary md bd (a₂.add il) (fun n => (a₁ n).add (ij n)) ?_
  have z := (drift_strong pm q c s i u v e L).add l
  rw [add_zero] at z
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ z
  intro n
  have x := ((a₁ n).sub a₂).norm
  have y := ((ij n).sub il).norm
  dsimp only
  erw [← integral_add x y]
  apply integral_mono (((a₁ n).add (ij n)).sub (a₂.add il)).norm (x.add y)
  intro y
  simp only [Pi.add_apply,Pi.sub_apply,add_sub_add_comm]
  exact norm_add_le _ _

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {S B A : ℝ} {a : ℕ → Space} {s : Sensors} {P : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z ι : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {T : ℕ → ℝ} {f : ℕ → ℝ → Total}

abbrev patch (W : Set Spacetime) (L : ℝ) := (volume.restrict W).prod (Average.ν L)

theorem Weak.centered_action (w : Sample T f S L C a s P F z g) (hi : StrictMono ι)
    {i : Fin 6} {G : Spacetime → Space → ℝ} (cg : LimitBox B G)
    {M : XP → ℝ}
    (r : Weak (phase S L) (fun n y => |aligned T F a z i (ι n) y.1 y.2 - G y.1 y.2|) M)
    {W : Set Spacetime} (mw : MeasurableSet W) (wk : W ⊆ K) (k : IsCompact K)
    (wa : W ⊆ slab A) (pre : A < S)
    (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (c : ∀ i, ContDiff ℝ 2 (φ i)) (supp : ∀ i, HasCompactSupport (φ i))
    (b : Sample.Singular L rate) (h : ∀ i, Measurable (rate i))
    (pd : ∀ n, 0 < δ n) (t : Tendsto δ atTop (𝓝[>] 0))
    (u : ∀ n, IntegrableOn (U n) W) (v : IntegrableOn V W)
    (e : Tendsto (fun n => ∫ x in W, ‖U n x - V x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, (drift m q φ i (U n) y + test (jumpWeight rate (δ n) φ) i y) *
      |centered F a z i (ι n) y.1 y.2 - G y.1 y.2| ∂patch W L) atTop
      (𝓝 (∫ y, (drift m q φ i V y + test (lapWeight rate φ) i y) * M y ∂patch W L)) := by
  let : IsFiniteMeasure (volume.restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono wk).trans_lt k.measure_lt_top⟩
  have ws : W ⊆ slab S := fun x hx => ⟨(wa hx).1,(wa hx).2.trans pre⟩
  have eq : (phase S L).restrict (W ×ˢ closedBall 0 L) = patch W L := by
    rw [phase,patch,Average.ν,Measure.prod_restrict,Measure.prod_restrict,
      Measure.restrict_restrict (mw.prod measurableSet_closedBall),
      inter_eq_left.mpr (Set.prod_mono ws (Subset.refl _))]
  have rw' := r.localize (mw.prod (measurableSet_closedBall (x:=(0:Space)) (ε:=L)))
  rw [eq] at rw'
  have m₀ n := ((w.observations.joint i (ι n)).sub cg.1).norm
  have b₀ (n) : ∀ᵐ y ∂patch W L,
      ‖|aligned T F a z i (ι n) y.1 y.2 - G y.1 y.2|‖ ≤ s.v.M+B := by
    rw [← eq]
    filter_upwards [ae_restrict_of_ae (w.observations.box i (ι n))] with y hy
    have q := cg.2 y.1 y.2
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hy.1).le.trans hy.2)
      ((abs_of_nonneg q.1).le.trans q.2))
  refine (rw'.action m₀ b₀ pm q c supp k ((ae_restrict_mem mw).mono fun _ f => wk f)
    b h pd t i u v e).congr' ?_
  filter_upwards [(w.mono.comp hi).tendsto_atTop.eventually (w.reach A pre)] with n hn
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem mw)] with y hy
  rw [aligned_eq (T:=T) (z:=z) (c:=a) (F:=F) (x:=y.1) (n:=ι n)
    ⟨(wa hy).1,(wa hy).2.trans_le hn⟩ i]

end Discrepancy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
