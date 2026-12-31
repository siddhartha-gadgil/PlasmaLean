/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSourceRate

/-! # Compact terminal probes transported at the relativistic neutron speed -/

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

def speed (p : Space) := Average.V (masses 5) p

def shift (s : ℝ) (q : Point) : Point := (q.1 + s • speed q.2,q.2)

theorem shift_add (s t : ℝ) (q : Point) : shift s (shift t q) = shift (s+t) q := by
  simp [shift,add_smul]; abel

theorem shift_zero (q : Point) : shift 0 q = q := by simp [shift]

def probe (T : ℝ) (φ : Point → ℝ) : Weight := fun j z =>
  if j = 5 then Spatial.clock z.1 * φ (shift (T-z.1) z.2) else 0

theorem probe_smooth (T : ℝ) (c : ContDiff ℝ 2 φ) (j : Fin 6) :
    ContDiff ℝ 2 (probe T φ j) := by
  unfold probe
  by_cases m : j = 5
  · simp only [m,ite_true]
    apply ContDiff.mul (Spatial.clock.contDiff.comp contDiff_fst)
    apply c.comp
    have s : ContDiff ℝ 2 speed := (Average.V_smooth (masses_pos 5)).of_le (by simp)
    unfold shift
    fun_prop
  simp [m,contDiff_const]

theorem probe_test (T : ℝ) (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    Test (probe T φ) := by
  refine ⟨fun j => (probe_smooth T c j).continuous,?_⟩
  intro i
  let R := fun z : ℝ × Point => (z.1,shift (z.1-T) z.2)
  have r : Continuous R := by
    have h : Continuous speed := (Average.V_smooth (masses_pos 5)).continuous
    unfold R shift
    fun_prop
  apply HasCompactSupport.intro ((Spatial.clock.hasCompactSupport.prod k).image r)
  intro z v
  by_contra j
  unfold probe at j
  split at j
  · apply v
    refine ⟨(z.1,shift (T-z.1) z.2),⟨subset_tsupport _ (left_ne_zero_of_mul j),
      subset_tsupport _ (right_ne_zero_of_mul j)⟩,?_⟩
    simp [R,shift_add,shift_zero]
  exact j rfl

theorem clock_one (p : t ∈ Icc (0:ℝ) 10) :
    (Spatial.clock : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 1 := by
  have h : dist t 0 < Spatial.clock.rIn := by
    rw [dist_zero_right,Real.norm_of_nonneg p.1]
    exact p.2.trans_lt (by norm_num [Spatial.clock])
  filter_upwards [closedBall_mem_nhds_of_mem h] with y hy
  exact Spatial.clock.one_of_mem_closedBall hy

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
