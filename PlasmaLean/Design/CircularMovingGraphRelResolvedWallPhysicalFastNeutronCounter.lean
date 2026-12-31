/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronScreen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronOpening

/-! # Uniform error for bounded families of neutron counters -/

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

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

def count (G : ℝ → Cloud) (Z : ℝ → RelJump.Square) (t : ℝ) :=
  ∫ s in Ioc (0:ℝ) t, ⟪G s,neutron (Z s)⟫

variable {G : ℝ → Cloud} {D C : ℝ}

theorem count_int (g : Continuous G) (b : ∀ s, ‖G s‖ ≤ D)
    (i : IntegrableOn Z (Ioc 0 t)) :
    IntegrableOn (fun s => ⟪G s,neutron (Z s)⟫) (Ioc (0:ℝ) t) := by
  have h := neutron_cont.comp_aestronglyMeasurable i.aestronglyMeasurable
  apply (i.norm.const_mul D).mono' (g.aestronglyMeasurable.inner h)
  filter_upwards with s
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (b s) (neutron_norm _) (norm_nonneg _) ((norm_nonneg _).trans (b s)))

theorem count_gap (g : Continuous G) (b : ∀ s, ‖G s‖ ≤ D)
    (i : IntegrableOn Z (Ioc 0 t)) (j : IntegrableOn V (Ioc 0 t)) :
    |count G Z t - count G V t| ≤ D * ∫ s in Ioc (0:ℝ) t, dist (Z s) (V s) := by
  have k : IntegrableOn (fun s => dist (Z s) (V s)) (Ioc 0 t) := by
    simp only [dist_eq_norm]; exact (i.sub j).norm
  rw [count,count,← integral_sub (count_int g b i) (count_int g b j),
    ← Real.norm_eq_abs,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((count_int g b i).sub (count_int g b j)).norm (k.const_mul D) ?_)
  intro s
  change ‖⟪G s,neutron (Z s)⟫ - ⟪G s,neutron (V s)⟫‖ ≤ D*dist (Z s) (V s)
  rw [← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [← dist_eq_norm]
  exact mul_le_mul (b s) (neutron_dist _ _) dist_nonneg ((norm_nonneg _).trans (b s))

theorem count_error (g : Continuous G) (b : ∀ s, ‖G s‖ ≤ D)
    (k : Charged.Tracking Z V C η) (c : 0 ≤ C)
    (e : η ∈ Ioc (0:ℝ) 1) (p : t ∈ Icc (0:ℝ) 10) :
    |count G Z t - count G V t| ≤ D * (10.5*C*η) := by
  obtain ⟨i,j,h,_⟩ := k.prefix c e p
  exact (count_gap g b i j).trans
    (mul_le_mul_of_nonneg_left h ((norm_nonneg _).trans (b 0)))

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
