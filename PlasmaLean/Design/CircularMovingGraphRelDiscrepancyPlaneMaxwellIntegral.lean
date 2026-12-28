/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellRegular

/-! # Spatial integrability of the signed weak terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable (c : Coordinates) {T : ℝ} {D : Set Space} {φ : ℝ × Space → ℝ}
variable {F : ℝ × ℝ → ℝ × Space} {G : ℝ × ℝ → ℝ}

def run (c : Coordinates) (x : ℝ × Space) := (x.1,c.axial x.2)

theorem run_meas : Measurable (run c) :=
  measurable_fst.prodMk (((c.frame.measurable).snd).comp measurable_snd)

def full (φ : ℝ × Space → ℝ) (F : ℝ × ℝ → ℝ × Space) (G : ℝ × ℝ → ℝ)
    (x : ℝ × Space) :=
  fderiv ℝ φ x ((F (run c x)).1,c.O.symm (F (run c x)).2) + φ x * G (run c x)

theorem off (h : Compact T D φ) (F : ℝ × ℝ → ℝ × Space) (G : ℝ × ℝ → ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 T) {x : Space} (hx : x ∉ D) :
    full c φ F G (s,x) = 0 := by
  have g := h.support s hs x hx
  have y : φ (s,x) = 0 := by_contra fun a => g (subset_tsupport _ a)
  simp [full,fderiv_of_notMem_tsupport ℝ g,y]

theorem integrable (k : IsCompact D) (h : Compact T D φ)
    (u : Regular T F) (v : Regular T G) :
    Integrable (full c φ F G) (strip T) := by
  let f := fun x => ((F (run c x)).1,c.O.symm (F (run c x)).2)
  have a := u.meas.comp (run_meas c)
  have b : Measurable f := a.fst.prodMk (c.O.symm.continuous.measurable.comp a.snd)
  have j := h.smooth.continuous_fderiv (by simp)
  have e : Continuous (fun x : ((ℝ × Space) →L[ℝ] ℝ) × (ℝ × Space) => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  have m : Measurable (full c φ F G) :=
    (e.measurable.comp (j.measurable.prodMk b)).add (h.smooth.continuous.measurable.mul
      (v.meas.comp (run_meas c)))
  have cp := (isCompact_Icc (a:=0) (b:=T)).prod k
  obtain ⟨P,p⟩ := cp.exists_bound_of_continuousOn h.smooth.continuous.continuousOn
  obtain ⟨Q,q⟩ := cp.exists_bound_of_continuousOn j.continuousOn
  obtain ⟨A,a₁⟩ := u.bound
  obtain ⟨B,b₁⟩ := v.bound
  have : IsLocallyFiniteMeasure (strip T) := by unfold strip; infer_instance
  have i : IntegrableOn (full c φ F G) (Icc 0 T ×ˢ D) (strip T) := by
    refine IntegrableOn.of_bound cp.measure_lt_top m.aestronglyMeasurable (|Q| * A + |P| * B) ?_
    filter_upwards [ae_restrict_mem cp.measurableSet] with x hx
    have l : ‖f x‖ ≤ A := by
      rw [show f x = ((F (run c x)).1,c.O.symm (F (run c x)).2) from rfl,
        Prod.norm_def,c.O.symm.norm_map]
      have u₁ := a₁ _ hx.1 (c.axial x.2)
      rw [Prod.norm_def] at u₁
      exact u₁
    refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans ?_) ?_)
    · exact mul_le_mul ((q x hx).trans (le_abs_self _)) l (norm_nonneg _) (abs_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul ((p x hx).trans (le_abs_self _)) (b₁ _ hx.1 _) (norm_nonneg _) (abs_nonneg _)
  refine (i.integrable_indicator cp.measurableSet).congr ?_
  have tm : ∀ᵐ x ∂strip T, x.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [tm] with x hx
  by_cases y : x.2 ∈ D
  · exact indicator_of_mem (show x ∈ Icc 0 T ×ˢ D from ⟨Ioc_subset_Icc_self hx,y⟩) _
  rw [indicator_of_notMem (show x ∉ Icc 0 T ×ˢ D from fun z => y z.2)]
  exact (off c h F G (Ioc_subset_Icc_self hx) y).symm

theorem int_face {A : ℝ → ℝ} {t : ℝ} (k : IsCompact D)
    (h : Compact T D φ) (ht : t ∈ Icc 0 T) (b : Line.Bounded A) :
    Integrable (fun x => φ (t,x) * A (c.axial x)) := by
  have j : HasCompactSupport (fun x => φ (t,x)) :=
    HasCompactSupport.intro k fun x hx => by_contra fun m =>
      h.support t ht x hx (subset_tsupport _ m)
  obtain ⟨B,l⟩ := b.2
  exact ((h.smooth.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    j).mul_bdd (b.1.comp c.frame.measurable.snd).aestronglyMeasurable
      (c := B) (ae_of_all _ fun _ => l _)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
