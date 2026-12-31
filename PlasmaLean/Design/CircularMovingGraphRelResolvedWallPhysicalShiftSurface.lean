/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftDensity
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSkinLinear

/-! # Counting thermal histories meeting internal sets with small tubes -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

/-- Volume of all neighbourhoods up to twice the reference distance.
The set may be entirely inside the gas. -/
def Tube (δ A : ℝ) (U : Set Space) :=
  ∀ t ∈ Ioc (0 : ℝ) (2 * δ),
    volume.real (thickening t U) ≤ A * t ∧ volume (thickening t U) ≠ ⊤

theorem tube_of_linear (h : Fast.Skin.Linear U) :
    ∃ δ > (0 : ℝ), ∃ A > (0 : ℝ), Tube δ A U := by
  obtain ⟨d,p,a,b,m⟩ := h
  exact ⟨d / 2,by positivity,a,b,fun t e => m t ⟨e.1,by linarith only [e.2]⟩⟩

def densityPrice (b : Family J x (Spatial.chargeUnit ε) M 10)
    (S : ℝ → Ray.MatrixField) (w Λ L δ A : ℝ) :=
  max (∑ i, |entries b S w Λ i|) (A * (2 * δ) * (crowd b L).toReal)

theorem tight (r : Physical d L hi α K) (a : Cuts.Regular D)
    (q : Process D r.system i P) (e : Process D r.system 2 E) (p : 0 < δ)
    (j : Tube δ A U) : EntryBound P U δ (densityPrice b S w Λ L δ A) := by
  constructor
  · rw [q.mass]
    refine (r.incoming_le a e i).trans ((le_abs_self _).trans (le_trans ?_ (le_max_left ..)))
    exact Finset.single_le_sum (f:=fun i => |entries b S w Λ i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  intro z m
  have h : 2 * (z * δ) ∈ Ioc (0 : ℝ) (2 * δ) := by
    exact ⟨mul_pos (by norm_num) (mul_pos m.1 p),
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left p.le m.2) (by norm_num)⟩
  obtain ⟨b₁,b₂⟩ := j _ h
  change P.real {z' | origin z' ∉ thickening (2 * (z * δ)) U}ᶜ ≤ _
  have t := entry_price r a q isOpen_thickening.measurableSet b₂
  refine le_trans (le_trans ?_ t) ((mul_le_mul_of_nonneg_right b₁ ENNReal.toReal_nonneg).trans ?_)
  · exact le_of_eq (congrArg P.real (by ext; simp))
  rw [show A * (2 * (z * δ)) * (crowd b L).toReal =
    A * (2 * δ) * (crowd b L).toReal * z by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) m.1.le

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
