/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailPacket

/-! # Incoming support of actual six-slot thermal histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier

open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic
namespace WallTail
open Occupation.Variable Orbit
variable {W D : Set Space} {s : SI.System W} {i : Fin 4} {P : Measure Book}

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W₀ : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W₀ S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d}

theorem start (r : Measurement d) (i : Fin 4) :
    ∀ᵐ a, ∀ᵐ p, radius i < ‖p‖ → r.cells 0 a (i.castSucc.castSucc,p) = 0 := by
  filter_upwards [Every.launch_eq r.traces,
      RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
      Measure.ae_ae_of_ae_prod d.profile.data.law] with z k j h
  have a := EventuallyEq.trans j h
  rw [k]
  filter_upwards [species_ae a i.castSucc.castSucc] with p l
  intro gt
  refine l.trans ?_
  apply profile_off x i _ _ _ _ _ gt
  rw [scale_eq]
  exact cold_range (Mollifier.range d.width _ z)

theorem slice_bound {R u : ℝ} {g : Species.Momentum → ℝ} {f : Space → ℝ}
    (h : Spatial.Matches R i.castSucc.castSucc (fun p => 10^20*g p) f)
    (e : ∀ᵐ p, u < ‖p‖ → g (i.castSucc.castSucc,p) ≤ 0) :
    ∀ᵐ p ∂(PhaseMoment.cap R).withDensity (fun p => ENNReal.ofReal (f p)), ‖p‖ ≤ u := by
  rw [PhaseMoment.cap,← withDensity_indicator measurableSet_ball]
  apply ae_iff.mpr
  rw [withDensity_apply _ (show MeasurableSet {p : Space | ¬ ‖p‖ ≤ u} from
    (measurableSet_le measurable_norm measurable_const).compl)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_of_ae h,ae_restrict_of_ae e,
    ae_restrict_mem (measurableSet_le measurable_norm measurable_const).compl] with p a b c
  change 10^20*g (i.castSucc.castSucc,p) = _ at a
  by_cases d : p ∈ ball (0:Space) R
  · rw [indicator_of_mem d] at a ⊢
    rw [← a,ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (b (lt_of_not_ge c)))]
  exact indicator_of_notMem d _

theorem launch (g : Spatial.Thermal s v.a.p b.P r.cells) (D : Set Space) (i : Fin 4) :
    Gross.Tree.Kinetic.sample D s i 0 (large (radius i)) = 0 := by
  let m := large_meas (radius i)
  have k : QuasiMeasurePreserving (fun z : Space => SI.light⁻¹ • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  rw [← lintegral_indicator_one m,Crossing.snapshot _ _ _ _ (measurable_one.indicator m)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_of_ae (k.ae (start r i))] with x e
  have a : ∀ᵐ p ∂SI.phase (s.u i) 0 x, ‖p‖ ≤ radius i :=
    slice_bound (g.density i 0 x) (e.mono fun _ j h => (j h).le)
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  exact a.mono fun _ t => indicator_of_notMem (not_lt_of_ge t) _

theorem creation (g : Spatial.Thermal s v.a.p b.P r.cells) (D : Set Space) (i : Fin 4) :
    created D s i (large (radius i)) = 0 := by
  rw [created_apply _ _ _ (large_meas _)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards with t
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards with x
  have a : ∀ᵐ p ∂sourceSlice (s.u i) t x, ‖p‖ ≤ radius i :=
    slice_bound (g.source i t x)
      (production_support v.sharp (r.packed_cells.packed _ _) i)
  exact measure_mono_null (fun _ h => (not_le_of_gt h)) (ae_iff.mp a)

end WallTail
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
