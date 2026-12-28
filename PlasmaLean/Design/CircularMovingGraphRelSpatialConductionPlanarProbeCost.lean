/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarProbeCurrent

/-! # Stability of the transverse probe in local space-time L¹ -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl
open Forms Fields.QSRank
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ} {q : AnglePoint}

abbrev sampleTube (T : ℝ) :=
  (volume.restrict (Ioc 0 T)).prod (volume.restrict (closedBall (0:Space) (1+T)))

def diskProjection (T : ℝ) (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint)
    (F : ℝ × Space → ℝ) (t : ℝ) :=
  ∫ x in closedBall (0:Space) (1+T), disk Ψ j q t x * F (t,x)

variable {F G : ℝ × Space → ℝ}

theorem disk_integrable (a : PhysicalFace Ψ j) (q : AnglePoint)
    (hf : Integrable F (sampleTube T)) :
    Integrable (fun y => disk Ψ j q y.1 y.2 * F y) (sampleTube T) := by
  obtain ⟨C,_,h⟩ := disk_bounded
  exact hf.bdd_mul (a.at_meas q).aestronglyMeasurable
    (.of_forall (fun _ => h _ _ _ _ _))

theorem disk_cost (a : PhysicalFace Ψ j) (q : AnglePoint)
    (hf : Integrable F (sampleTube T)) (hg : Integrable G (sampleTube T))
    (bd : ∀ t x, ‖disk Ψ j q t x‖ ≤ C) :
    (∫ t in Ioc 0 T, |diskProjection T Ψ j q F t - diskProjection T Ψ j q G t|) ≤
      C * ∫ t in Ioc 0 T, ∫ x in closedBall (0:Space) (1+T), |F (t,x) - G (t,x)| := by
  have f := disk_integrable a q hf
  have g := disk_integrable a q hg
  have sub := (hf.sub hg).abs
  rw [← integral_const_mul]
  apply integral_mono_ae (f.integral_prod_left.sub g.integral_prod_left).abs
    (sub.integral_prod_left.const_mul C)
  filter_upwards [f.prod_right_ae,g.prod_right_ae,sub.prod_right_ae] with t i k b
  simp only [Pi.sub_apply,← integral_sub i k,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  apply integral_mono (i.sub k).norm (b.const_mul C)
  intro x
  simp only [Pi.sub_apply,← mul_sub,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using bd t x)
    (abs_nonneg _)

theorem probe_integrable {f : ℝ → Total} (present : Presented T e L f)
    (a : PhysicalFace Ψ j) (Λ : ℝ) (q : AnglePoint) :
    IntegrableOn (probeCurrent T e L Λ f Ψ j q) (Ioc 0 T) := by
  obtain ⟨K,_,k,eq⟩ := present.shift (Λ • movedPoint Ψ j q)
  let u : Space →L[ℝ] ℝ := innerSL ℝ (secondAxis Ψ j q)
  have i := (u.integrable_comp k).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := closedBall (0:Space) (1+T))))
  refine (disk_integrable a q i).integral_prod_left.congr ?_
  filter_upwards [eq] with t ht
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae ht] with x hx
  rw [hx]
  unfold u
  rw [innerSL_apply_apply,real_inner_comm]

theorem line_integrable (u : Realization T e M P D Z L d par angle H l r₀) (v : Space) :
    Integrable (fun y : ℝ × Space => normalCurrent u (y.1,⟪y.2,v⟫) 1) (sampleTube T) := by
  have reg := Plane.regular_current u T
  obtain ⟨C,b⟩ := reg.bound
  have c : Continuous (fun y : ℝ × Space => (y.1,⟪y.2,v⟫)) :=
    continuous_fst.prodMk (continuous_snd.inner continuous_const)
  have m := (PiLp.continuous_apply 2 _ 1).measurable.comp (reg.meas.comp c.measurable)
  let : IsFiniteMeasure (volume.restrict (closedBall (0:Space) (1+T))) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  refine Integrable.of_bound m.aestronglyMeasurable C ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with y h
  exact (PiLp.norm_apply_le _ _).trans (b y.1 (Ioc_subset_Icc_self h) _)

/-- The error in the disk-averaged current is bounded by one universal
multiple of the three-dimensional projected current error. -/
theorem probe_cost {f : ℝ → Total} (present : Presented T e L f)
    (a : PhysicalFace Ψ j) (Λ : ℝ) (q : AnglePoint)
    (u : Realization T e M P D Z L d par angle H l r₀)
    (bd : ∀ t x, ‖disk Ψ j q t x‖ ≤ C) :
    (∫ t in Ioc 0 T, |probeCurrent T e L Λ f Ψ j q t -
      signal e L (linePhase u.b u.g) t|) ≤
        C * projectedGap e L T (closedBall 0 (1+T)) (Λ • movedPoint Ψ j q)
          (secondAxis Ψ j q) (outward Ψ j q) f (normalCurrent u) := by
  obtain ⟨K,_,k,eq⟩ := present.shift (Λ • movedPoint Ψ j q)
  let v : Space →L[ℝ] ℝ := innerSL ℝ (secondAxis Ψ j q)
  let F (y : ℝ × Space) := v (K y)
  let G (y : ℝ × Space) := normalCurrent u (y.1,⟪y.2,outward Ψ j q⟫) 1
  have i : Integrable F (sampleTube T) :=
    (v.integrable_comp k).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have g : Integrable G (sampleTube T) := line_integrable u _
  have pr := disk_cost a q i g bd
  have read (t : ℝ) (ht : ∀ᵐ x, K (t,x) =
      kineticCurrent e L (f t) (x + Λ • movedPoint Ψ j q)) :
      ∀ᵐ x ∂volume.restrict (closedBall (0:Space) (1+T)), F (t,x) =
        ⟪kineticCurrent e L (f t) (x + Λ • movedPoint Ψ j q),secondAxis Ψ j q⟫ := by
    filter_upwards [ae_restrict_of_ae ht] with x hx
    unfold F v
    rw [hx,innerSL_apply_apply,real_inner_comm]
  refine le_trans (le_of_eq ?_) (pr.trans_eq ?_)
  · refine integral_congr_ae ?_
    filter_upwards [eq,ae_restrict_mem measurableSet_Ioc] with t ht time
    have j₁ : diskProjection T Ψ j q F t = probeCurrent T e L Λ f Ψ j q t := by
      refine integral_congr_ae ?_
      filter_upwards [read t ht] with x hx
      rw [hx]
    have j₂ : diskProjection T Ψ j q G t = signal e L (linePhase u.b u.g) t :=
      disk_reduces (a.rotation q) u (Ioc_subset_Icc_self time)
    rw [j₁,j₂]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [eq] with t ht
  refine integral_congr_ae ?_
  filter_upwards [read t ht] with x hx
  rw [hx]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
