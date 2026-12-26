/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRegularityMetric
public import PlasmaLean.Design.CircularMovingGraphRegularityData

/-! # Tangential energy regularity of the actual weak graph correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology Metric
open scoped ContDiff

namespace GraphMetric

open MeasureTheory
open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

private theorem spatial_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Ω : Set Space} (cp : IsCompact K) (op : IsOpen Ω) (sub : K ⊆ Ω)
    {f : Space → E} {n : ℕ} (sm : ContDiffOn ℝ n f Ω) :
    ∃ g : Space → E, ContDiff ℝ n g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) K)
  have subχ : tsupport χ ⊆ cthickening δ K := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have comp : HasCompactSupport χ := cp.cthickening.of_isClosed_subset (isClosed_tsupport χ) subχ
  refine ⟨χ • f,contDiff_iff_contDiffAt.mpr ?_,comp.smul_right,?_⟩
  · intro x
    by_cases hx : x ∈ Ω
    · exact (show ContDiff ℝ n χ by simpa using smooth).contDiffAt.smul
        (sm.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport χ from fun h => hx (hδ (subχ h)))] with y hy
      simp [show χ y = 0 from hy]
  · intro x hx
    have m : x ∈ thickening (δ/2) K := self_subset_thickening (half_pos pδ) K hx
    filter_upwards [isOpen_thickening.mem_nhds m] with y hy
    simp [(one y).mp (thickening_subset_cthickening _ _ hy)]


variable {U Ω : Set Space} {B : Space → Space} {n : ℕ}

/-- Realize the weak source by a globally Cⁿ compactly supported field, using
reference data only near the active part of the integration domain. -/
theorem local_source (cp : IsCompact L) (fix : ∀ t y, y ∉ L → D t y = 0)
    (op : IsOpen Ω) (sub : closure U ∩ L ⊆ Ω) (cb : ContDiffOn ℝ n B Ω)
    {t : X} (ca : ContDiff ℝ n (metric D t)) :
    ∃ F : Space → Space, ContDiff ℝ n F ∧ HasCompactSupport F ∧
      ∀ y ∈ U, F y = B y - metric D t y (B y) := by
  obtain ⟨b,c,k,eq⟩ := spatial_cut (cp.inter_left isClosed_closure) op sub cb
  refine ⟨fun y => b y - metric D t y (b y),c.sub (ca.clm_apply c),?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact cp
    intro y h
    by_contra hy
    exact h (by simp [metric_off D cp fix t y hy])
  intro y hy
  by_cases hl : y ∈ L
  · simp only [(eq y ⟨subset_closure hy,hl⟩).self_of_nhds]
  simp [metric_off D cp fix t y hl]

/-- At every sufficiently small graph displacement, all weak corrections have
strong tangential L² derivatives through order n provided the spatial displacement
has one extra derivative. This applies to every domain-preserving shift. -/
theorem correction_regular (cp : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0)
    (mu : MeasurableSet U) (op : IsOpen Ω) (sub : closure U ∩ L ⊆ Ω)
    (cb : ContDiffOn ℝ n B Ω) :
    ∀ᶠ t in 𝓝 (0:X), ContDiff ℝ (n+1) (D t) → ∀ v : gradientSpace U,
      WeakCorrection D U B t v → ∀ P : AmbientShift, (∀ s, P.move s '' U = U) →
        ContDiff ℝ n (fun s => P.pullGradient U s v) := by
  obtain ⟨A,c,e⟩ := graph_metric D cp sm fix
  have i0 : (compress U A 0).IsInvertible := by
    rw [compress_zero D U e.self_of_nhds]
    exact ⟨ContinuousLinearEquiv.refl ℝ (gradientSpace U),rfl⟩
  filter_upwards [e,(compress_smooth U c).continuousAt.eventually i0.eventually_nhds,
    metric_spatial D cp sm fix n] with t et it reg ct v sol P inv
  have ca := reg ct
  obtain ⟨F,cf,kf,ef⟩ := local_source D cp fix op sub cb ca
  have cm : ContDiff ℝ n (⇑(A t)) := by rw [show ⇑(A t) = metric D t from funext et]; exact ca
  have off (y : Space) (hy : y ∉ L) : A t y = ContinuousLinearMap.id ℝ Space :=
    (et y).trans (metric_off D cp fix t y hy)
  apply P.orbit_regular mu inv
  apply P.gradient_regular mu inv A t cm cp off it cf kf
  intro u
  rw [compress_pair D U et,sol]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem mu,testVector_ae U u] with y hy hu
  rw [ef y hy]
  exact congrArg (fun z => ⟪B y - metric D t y (B y),z⟫) hu

/-- The baseline joint C² hypothesis suffices for one strong angular derivative. -/
theorem correction_one (cp : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0)
    (mu : MeasurableSet U) (op : IsOpen Ω) (sub : closure U ∩ L ⊆ Ω)
    (cb : ContDiffOn ℝ 1 B Ω) :
    ∀ᶠ t in 𝓝 (0:X), ∀ v : gradientSpace U, WeakCorrection D U B t v →
      ∀ P : AmbientShift, (∀ s, P.move s '' U = U) →
        ContDiff ℝ 1 (fun s => P.pullGradient U s v) := by
  filter_upwards [correction_regular D cp sm fix mu op sub (n := 1) (by simpa using cb)] with t ht
  have ct : ContDiff ℝ 2 (D t) := sm.comp (contDiff_const.prodMk contDiff_id)
  simpa using ht (by norm_num; exact ct)

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
