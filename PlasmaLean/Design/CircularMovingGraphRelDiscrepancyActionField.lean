/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.MeasureTheory.Integral.Bochner.Lp
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyAction

/-! # Weak-star compactness of bounded discrepancies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

namespace Discrepancy

open Transport
open Average (Spacetime)
variable {A r : ℝ} {b : Space} {τ : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {u : ∀ n, History (τ n)} {a : ℕ → Space} {z : ℕ → ℕ} {p : ∀ n, 0 ≤ τ n}
    {D : ℕ → Flight.Field} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {V : MaxwellGroup.State} {W : ℕ → ℝ → MaxwellGroup.State}

def observed (k : ℕ → MaxwellGroup.Kernel) (p : ∀ n, 0 ≤ τ n)
    (u : ∀ n, History (τ n)) (D : ℕ → Flight.Field) (a : ℕ → Space) (z : ℕ → ℕ)
    (n : ℕ) (y : Spacetime) : Values :=
  ((k (z n)).observe (extend (p (z n)) (u (z n)) y.fst) (a (z n)+y.snd),
    (D (z n)).val y.fst (a (z n)+y.snd))

theorem observed_cont (n : ℕ) : Continuous (observed k p u D a z n) := by
  have s : Continuous (fun y : Spacetime => a (z n) + y.snd) :=
    continuous_const.add (WithLp.continuous_snd ..)
  have t := WithLp.continuous_fst 2 ℝ Space
  exact ((k (z n)).observe_joint.comp
    (s.prodMk ((extend_cont (p (z n)) (u (z n))).comp t))).prodMk
    ((D (z n)).cont.comp (t.prodMk s))

def window (A : ℝ) (b : Space) (r : ℝ) : Set Spacetime :=
  slab A ∩ (fun y : Spacetime => y.snd) ⁻¹' ball b r

theorem window_meas : MeasurableSet (window A b r) :=
  (measurableSet_Ioo.preimage (WithLp.continuous_fst ..).measurable).inter
    (measurableSet_ball.preimage (WithLp.continuous_snd ..).measurable)

theorem window_compact (A : ℝ) (b : Space) (r : ℝ) :
    ∃ K, IsCompact K ∧ window A b r ⊆ K := by
  refine ⟨_,((isCompact_Icc (a:=(0:ℝ)) (b:=A)).prod (isCompact_closedBall b r)).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.continuous,fun y hy => ?_⟩
  exact ⟨(y.fst,y.snd),⟨Ioo_subset_Icc_self hy.1,ball_subset_closedBall hy.2⟩,rfl⟩

theorem observed_int (n : ℕ) : IntegrableOn (observed k p u D a z n) (window A b r) := by
  obtain ⟨K,c,h⟩ := window_compact A b r
  exact ((observed_cont n).continuousOn.integrableOn_compact c).mono_set h

abbrev region (A : ℝ) (b : Space) (r : ℝ) :=
  (volume.restrict (Ioo (0:ℝ) A)).prod (volume.restrict (ball b r))

theorem window_preserves : MeasurePreserving (WithLp.toLp 2) (region A b r)
    (volume.restrict (window A b r)) := by
  rw [region,Measure.prod_restrict,← Measure.volume_eq_prod]
  exact (WithLp.volume_preserving_toLp ℝ Space).restrict_preimage window_meas


theorem observed_limit
    (inc : Background (D ∘ z) (a ∘ z) b r A H)
    (e : ∀ n t, ∀ᵐ y, W n t y = (k (z n)).observe
      (extend (p (z n)) (u (z n)) t) (a (z n)+y))
    (j : IntegrableOn J (Ioc 0 A))
    (d : TendstoUniformlyOn (fun n t => localization b r (W n t))
      (fun t => localization b r (forced V (fun s => -J s) t)) atTop (Icc 0 A))
    {Y : Spacetime → Values} (m : Measurable Y) (iy : IntegrableOn Y (window A b r))
    (eq : ∀ᵐ t ∂volume.restrict (Ioo 0 A), ∀ᵐ x ∂volume.restrict (ball b r),
      Y (WithLp.toLp 2 (t,x)) = pair (forced V (fun s => -J s) t) H x) :
    Tendsto (fun n => ∫ y in window A b r, ‖observed k p u D a z n y - Y y‖)
      atTop (𝓝 0) := by
  let U := forced V (fun s => -J s)
  let N := ‖V‖ + ∫ s in Ioc 0 A, ‖J s‖
  have l (t) (h : t ∈ Icc 0 A) : ‖U t‖ ≤ N := Transport.response_bound V j h
  obtain ⟨B,g⟩ := inc.pair_bound d l
  let Z := fun n (y : ℝ × Space) =>
    ‖observed k p u D a z n (WithLp.toLp 2 y) - Y (WithLp.toLp 2 y)‖
  let G := fun n t => ∫ x in ball b r, Z n (t,x)
  have cm (n) : Measurable (Z n) := (((observed_cont n).measurable.sub m).norm.comp
    (WithLp.volume_preserving_toLp ℝ Space).measurable)
  have t : ∀ᵐ t ∂volume.restrict (Ioo 0 A), ∀ n, G n t = ∫ x in ball b r,
      ‖pair (U t) H x - pair (W n t) (Transport.incident (D ∘ z) (a ∘ z) n t) x‖ := by
    filter_upwards [eq] with t ht n
    apply integral_congr_ae
    filter_upwards [ht,ae_restrict_of_ae (e n t)] with x hx q
    unfold Z
    rw [hx,norm_sub_rev]
    simp only [pair,q,observed,Transport.incident,Function.comp_apply]
    rfl
  have lim : Tendsto (fun n => ∫ y in Ioo 0 A, G n y) atTop (𝓝 0) := by
    let C := Real.sqrt (volume.real (ball b r)) * N + (∫ x in ball b r, ‖H x‖) + B
    suffices h : Tendsto (fun n => ∫ y in Ioo 0 A, G n y) atTop
        (𝓝 (∫ _ in Ioo (0:ℝ) A, (0:ℝ))) by simpa using h
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun n => ((show StronglyMeasurable (Function.uncurry (fun t x => Z n (t,x))) from (cm n).stronglyMeasurable).integral_prod_right (ν:=volume.restrict (ball b r))).aestronglyMeasurable)
      ?_ (integrableOn_const (μ:=volume) (s:=Ioo (0:ℝ) A) measure_Ioo_lt_top.ne) ?_
    · filter_upwards [g] with n hn
      filter_upwards [t,ae_restrict_mem measurableSet_Ioo] with t ht h
      have hv := Ioo_subset_Icc_self h
      rw [ht,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have ix := (pair_int (U t) inc.localInt).norm
      have iy := (pair_int (W n t) (incident_int (D ∘ z) (a ∘ z) b r n t)).norm
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (ix.add iy)
        (ae_of_all _ fun _ => norm_sub_le _ _)).trans ?_
      rw [integral_add' ix iy]
      exact add_le_add ((Transport.pair_bound _ inc.localInt).trans (add_le_add
        (mul_le_mul_of_nonneg_left ((localization_bound b r _).trans (l t hv)) (Real.sqrt_nonneg _)) le_rfl)) (hn t hv)
    filter_upwards [t,ae_restrict_mem measurableSet_Ioo] with t ht h
    exact (inc.pair_limit d (Ioo_subset_Icc_self h)).congr fun n => (ht n).symm
  apply lim.congr
  intro n
  rw [← window_preserves.integral_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph.measurableEmbedding]
  exact (integral_prod _ ((window_preserves.integrable_comp_emb
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph.measurableEmbedding).mpr
      (((observed_int n).sub iy).norm))).symm

theorem limit_rep (V : MaxwellGroup.State) (j : IntegrableOn J (Ioc 0 A))
    (h : Measurable H) (hi : IntegrableOn H (ball b r)) :
    ∃ Y : Spacetime → Values, Measurable Y ∧ IntegrableOn Y (window A b r) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 A), ∀ᵐ x ∂volume.restrict (ball b r),
      Y (WithLp.toLp 2 (t,x)) = pair (forced V (fun s => -J s) t) H x := by
  let G := (Ioc 0 A).indicator (fun s => -J s)
  have c : Continuous (forced V G) :=
    forced_local_cont V (j.neg.integrable_indicator measurableSet_Ioc).locallyIntegrable
  have eq (t : ℝ) (ht : t ∈ Ioo 0 A) : forced V G t = forced V (fun s => -J s) t := by
    unfold forced interaction
    rw [intervalIntegral.integral_of_le ht.1.le,intervalIntegral.integral_of_le ht.1.le]
    congr 2
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    rw [show G x = -J x from indicator_of_mem (show x ∈ Ioc 0 A from
      ⟨hx.1,hx.2.trans ht.2.le⟩) _]
  have l : IntegrableOn (forced V G) (Ioo 0 A) :=
    (c.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨X,m,d,_⟩ := (show Integrable _ _ from l).exists_integral_Lp_representative
    (Or.inr inferInstance)
  let Y : Spacetime → Values := fun y => (X y.fst y.snd,H y.snd)
  have my : Measurable Y := (m.measurable.comp
    ((WithLp.continuous_fst 2 ℝ Space).measurable.prodMk
      (WithLp.continuous_snd 2 ℝ Space).measurable)).prodMk
    (h.comp (WithLp.continuous_snd 2 ℝ Space).measurable)
  have e : ∀ᵐ t ∂volume.restrict (Ioo 0 A), ∀ᵐ x ∂volume.restrict (ball b r),
      Y (WithLp.toLp 2 (t,x)) = pair (forced V (fun s => -J s) t) H x := by
    filter_upwards [d,ae_restrict_mem measurableSet_Ioo] with t et ht
    filter_upwards [ae_restrict_of_ae et] with x ex
    rw [← eq t ht]
    exact Prod.ext ex.symm rfl
  refine ⟨Y,my,?_,e⟩
  apply (window_preserves.integrable_comp_emb
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph.measurableEmbedding).mp
  apply (integrable_prod_iff (my.comp (window_preserves (A:=A) (b:=b) (r:=r)).measurable).aestronglyMeasurable).mpr
  refine ⟨e.mono fun t et => (pair_int (forced V (fun s => -J s) t) hi).congr (et.mono fun _ l => l.symm),?_⟩
  let N := ‖V‖ + ∫ s in Ioc 0 A, ‖J s‖
  have ms := my.comp (window_preserves (A:=A) (b:=b) (r:=r)).measurable
  have mm : StronglyMeasurable (Function.uncurry
      (fun t x => ‖Y (WithLp.toLp 2 (t,x))‖)) := ms.norm.stronglyMeasurable
  refine Integrable.of_bound (mm.integral_prod_right (ν:=volume.restrict (ball b r))).aestronglyMeasurable
    (Real.sqrt (volume.real (ball b r))*N + ∫ x in ball b r, ‖H x‖) ?_
  filter_upwards [e,ae_restrict_mem measurableSet_Ioo] with t et ht
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    integral_congr_ae (et.mono fun _ l => congrArg norm l)]
  exact (Transport.pair_bound _ hi).trans (add_le_add
    (mul_le_mul_of_nonneg_left ((localization_bound b r _).trans
      (Transport.response_bound V j (Ioo_subset_Icc_self ht))) (Real.sqrt_nonneg _)) le_rfl)

theorem field_limit {j : ℝ → Space → Fiber}
    (inc : Background (D ∘ z) (a ∘ z) b r A H)
    (resp : Response p k u a z b r A V j) :
    ∃ J : ℝ → MaxwellGroup.State, IntegrableOn J (Ioc 0 A) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 A), ⇑(J t) =ᵐ[volume]
        (ball b (r+1+A+1)).indicator (j t)) ∧
    ∃ Y : Spacetime → Values, Measurable Y ∧ IntegrableOn Y (window A b r) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 A), ∀ᵐ x ∂volume.restrict (ball b r),
        Y (WithLp.toLp 2 (t,x)) = pair (forced V (fun s => -J s) t) H x) ∧
      Tendsto (fun n => ∫ y in window A b r, ‖observed k p u D a z n y - Y y‖)
        atTop (𝓝 0) := by
  obtain ⟨J,j,h,W,e,d⟩ := resp
  obtain ⟨Y,m,i,l⟩ := limit_rep V j inc.meas inc.localInt
  exact ⟨J,j,h,Y,m,i,l,observed_limit inc e j d m i l⟩

end Discrepancy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
