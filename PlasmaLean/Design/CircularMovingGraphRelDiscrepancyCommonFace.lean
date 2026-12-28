/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonPatch
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedPair

/-! # The common field comparison on almost every terminal face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Common
open Column Column.Sheet Column.Change.Wedge Rotate Rel.Kernel.Local.Reaction
open Transport

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P D Z L d par angle H l r₀)
    {S B t C R ρ : ℝ} {U : Spacetime → Values} {A : Set Space}
    {g W : SpaceSlots} {b : Space} {m : Fin 6 → Remove.Domain → ℝ} {f : Cone.Box}
    {Y : Space → MaxwellGroup.Fiber} {H₀ : Space → Space}

theorem causal (j : f.Wedge T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x : Space,
      t < |c.axial x| → lift c f (WithLp.toLp 2 (t,x)) = 0 := by
  filter_upwards [j] with t h
  have m : Measurable (fun x : ℝ × Cone.Tangent => f.val t x.1 x.2) :=
    f.meas.comp (measurable_const.prodMk measurable_id)
  have a : ∀ᵐ x ∂(volume : Measure ℝ).prod (volume : Measure Cone.Tangent),
      t < |x.1| → f.val t x.1 x.2 = 0 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · have k := measurableSet_lt (measurable_const (a:=t))
        (show Measurable (fun x : ℝ × Cone.Tangent => |x.1|) from continuous_fst.abs.measurable)
      convert k.compl.union (measurableSet_eq_fun m (measurable_const (a:=0))) using 1
      ext x
      simp [imp_iff_not_or]
    filter_upwards [h] with z hz
    by_cases u : t < |z|
    · exact (hz u).mono fun _ b _ => b
    exact ae_of_all _ fun _ q => (u q).elim
  have v := Measure.measurePreserving_swap.quasiMeasurePreserving.ae a
  rw [← Measure.volume_eq_prod] at v
  exact c.frame_preserving.quasiMeasurePreserving.ae v

theorem Fits.last (h : Fits c r T (ball b ρ) U W m f) (j : f.Wedge T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂volume.restrict (ball b ρ),
      lift c f (WithLp.toLp 2 (t,x)) ≠ 0 → |c.axial x| ≤ T+1 ∧
        lift c f (WithLp.toLp 2 (t,x)) ≤ fieldGap c r U (WithLp.toLp 2 (t,x)) := by
  have p := (WithLp.volume_preserving_ofLp ℝ Space).restrict_preimage
    ((measurableSet_Ioo (a:=(0:ℝ)) (b:=T)).prod (measurableSet_ball (x:=b) (ε:=ρ)))
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Icc] at p
  have a := Measure.ae_ae_of_ae_prod ((p.symm
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph.toMeasurableEquiv).quasiMeasurePreserving.ae
      h.field)
  filter_upwards [a,causal c j,ae_restrict_mem measurableSet_Icc] with t ht h₀ l
  filter_upwards [ht,ae_restrict_of_ae h₀] with x k e ne
  have z : |c.axial x| ≤ T := (le_of_not_gt fun l => ne (e l)).trans l.2
  exact ⟨by linarith,(k (show |c.axial x| ≤ T+2 by linarith)).symm.le⟩

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
