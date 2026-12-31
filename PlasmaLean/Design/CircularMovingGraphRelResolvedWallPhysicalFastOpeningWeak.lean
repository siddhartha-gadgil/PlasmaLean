/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningMesh
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalTransfer

/-! # Testing the spin profile at varying times -/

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


namespace Opening

variable {a : Preparation} {x : Zone a c 1} {e R₀ A Z : ℝ} {Ω : Set Space} {D : Data}
    {t : ℝ} {v : ℕ → ℝ} (h : SpatialLaunch x e R₀ A Z Ω D)
    (p : ∀ i, 0 ≤ α i)
include h p

theorem weak (w : Tendsto v atTop (𝓝 t)) (u : ∀ n, 0 ≤ v n) :
    Onset.tested (fun n => spin x e D α (v n)) (spin x e D α t) := by
  intro φ c k
  have m : MemLp φ 2 Species.ν := c.memLp_of_hasCompactSupport k
  refine tendsto_integral_of_dominated_convergence (fun z => envelope x e D z * ‖φ z‖)
    (fun n => (spin_bound h p (u n)).mem.aestronglyMeasurable.mul m.aestronglyMeasurable)
    ((envelope_memLp h 2).integrable_mul m.norm) ?_ ?_
  · intro n
    apply ae_of_all
    intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (angular_bound (cubic_nonneg p) x e D (u n) z)
      (norm_nonneg _)
  refine ae_of_all _ fun z => (Tendsto.mul_const (φ z) ?_)
  unfold spin Angular.angular limitTrace Angular.evolve
  apply tendsto_finsetSum
  intro k _
  exact ((tendsto_const_nhds.mul w).rexp).mul_const _

/-- Weak limits preserve an error bound against the moving spin profile. -/
theorem close (w : Tendsto v atTop (𝓝 t)) (u : ∀ n, 0 ≤ v n) (a : 0 ≤ t)
    {f : Species.Phase → ℝ} {g : ℕ → Species.Phase → ℝ}
    (m : MemLp f 2 Species.ν) (q : Onset.tested g f)
    (b : ∀ᶠ n in atTop, Bound (g n - spin x e D α (v n)) η) :
    Bound (f - spin x e D α t) η := by
  have pm := (spin_bound h p a).mem
  apply Onset.lower (m.sub pm) b.exists.choose_spec.nonneg b
  intro φ c k
  have l : MemLp φ 2 Species.ν := c.memLp_of_hasCompactSupport k
  have j (u : Species.Phase → ℝ) (d : MemLp u 2 Species.ν)
      (z : ℝ) (a : 0 ≤ z) :
      (∫ y, (u - spin x e D α z) y * φ y ∂Species.ν) =
      (∫ y, u y * φ y ∂Species.ν) -
        ∫ y, spin x e D α z y * φ y ∂Species.ν := by
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub (d.integrable_mul l) ((spin_bound h p a).mem.integrable_mul l)
  rw [j f m t a]
  refine ((q φ c k).sub (weak h p w u φ c k)).congr' ?_
  filter_upwards [b] with n y
  exact (j _ (by
    have r := y.mem.add (spin_bound h p (u n)).mem
    rwa [sub_add_cancel] at r) _ (u n)).symm

end Opening

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
