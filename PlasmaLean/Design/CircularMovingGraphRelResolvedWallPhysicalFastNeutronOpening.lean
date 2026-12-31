/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronRate

/-! # Neutron error at very short flight times -/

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

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

variable {C : ℝ}
open Charged

theorem error_integral (k : Tracking Z V C η) (c : 0 ≤ C)
    (e : η ∈ Ioc (0:ℝ) 1) (p : t ∈ Icc (0:ℝ) 10) :
    dist (cloud Z t) (cloud V t) ≤ C * (∫ s in Ioc (0:ℝ) t, Charged.wave η s) := by
  obtain ⟨i,j,_⟩ := k.prefix c e p
  have m : IntegrableOn (Charged.wave η) (Ioc 0 t) :=
    ((wave_continuous η).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have l : IntegrableOn (fun s => dist (Z s) (V s)) (Ioc 0 t) := by
    simp only [dist_eq_norm]; exact (i.sub j).norm
  refine (cloud_error i j).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae l (m.const_mul C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
  exact k.point s ⟨h.1.le,h.2.trans p.2⟩

theorem error_precise (k : Tracking Z V C η) (c : 0 ≤ C)
    (e : η ∈ Ioc (0:ℝ) 1) (p : t ∈ Icc (0:ℝ) 10) :
    dist (cloud Z t) (cloud V t) ≤ C *
      (t*η + η^2/2 * (1-Real.exp (-(2*(η^2)⁻¹)*t))) := by
  rw [← wave_primitive e.1 p.1]
  exact error_integral k c e p

theorem error_min (k : Tracking Z V C η) (c : 0 ≤ C)
    (e : η ∈ Ioc (0:ℝ) 1) (p : t ∈ Icc (0:ℝ) 10) :
    dist (cloud Z t) (cloud V t) ≤ min t η * (10.5*C) := by
  have m : IntegrableOn (Charged.wave η) (Ioc 0 t) :=
    ((wave_continuous η).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have a : (∫ s in Ioc (0:ℝ) t, Charged.wave η s) ≤ 10.5 * min t η := by
    rcases le_total t η with y|y
    · rw [min_eq_left y]
      refine (integral_mono_ae m (integrableOn_const (s:=Ioc (0:ℝ) t) (C:=2)
        (measure_Ioc_lt_top.ne)) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s u
        have v : -(2*(η^2)⁻¹)*s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by positivity)) u.1.le
        exact (add_le_add e.2 (Real.exp_le_one_iff.mpr v)).trans_eq (by norm_num)
      rw [setIntegral_const,Real.volume_real_Ioc_of_le p.1,sub_zero,smul_eq_mul]
      linarith [p.1]
    rw [min_eq_right y]
    exact wave_price e p
  exact (error_integral k c e p).trans
    ((mul_le_mul_of_nonneg_left a c).trans_eq (by ring))

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
