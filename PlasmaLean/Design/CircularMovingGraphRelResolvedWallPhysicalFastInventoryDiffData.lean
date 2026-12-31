/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftMoment
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryProbe
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryRate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftDensity
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnGain

/-! # Radial diffusivity at a fixed observation volume -/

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


namespace Inventory
open scoped Pointwise
open WallDiffusion

variable {A D : Set Space} {i : Fin 4} {t K : ℝ}

theorem diff_cont (i : Fin 4) : Continuous (diffusivity i) :=
  (continuous_norm.pow 3).mul ((SI.speed_smooth i).continuous.norm.pow 2)

theorem diff_invariant (i : Fin 4) : Angular.Invariant (diffusivity i) := by
  intro p q h
  simp only [diffusivity, SI.speed, Cuts.Capped.speedField, Cuts.Capped.shellEnergy,
    norm_smul, h]

theorem diff_pos (i : Fin 4) {p : Space} (n : p ≠ 0) : 0 < diffusivity i p := by
  have u := norm_pos_iff.mpr n
  have l := light_pos
  have c := Cuts.Capped.shell_pos (SI.rest_pos i) p
  simp only [diffusivity, SI.speed, Cuts.Capped.speedField, norm_smul, Real.norm_eq_abs]
  positivity

/-- The physical observation volume in the spatial variables of the reaction system. -/
def window (D : Set Space) : Set Space := SI.light⁻¹ • D

theorem window_open (d : Cuts.Regular D) : IsOpen (window D) :=
  d.op.smul₀ (inv_ne_zero light_pos.ne')

theorem window_finite (d : Cuts.Regular D) : volume (window D) ≠ ⊤ := by
  have k := (d.bd.isCompact_closure).image
    (show Continuous (fun z : Space => SI.light⁻¹ • z) by fun_prop)
  exact ne_top_of_le_ne_top (k.measure_lt_top (μ:=volume)).ne
    (measure_mono (image_mono subset_closure))

/-- One time slice of the diffusivity integral in kinetic coordinates. -/
def diffSlice (A : Set Space) (i : Fin 4) (F : Species.Phase → ℝ) : ℝ :=
  ∫ x in A, ∫ p : Space, F (x,i.castSucc.castSucc,p) * diffusivity i p

/-- The physical trace predicted directly by a radial density. -/
def diffusion (D : Set Space) (Y : ℝ → RelJump.Square) (i : Fin 4) : ℝ :=
  ∫ t in Ioc (0:ℝ) 10, ((10:ℝ)^20 * SI.light^3) * diffSlice (window D) i (Y t)

def diffTest (L : ℝ) (i : Fin 4) := test L i.castSucc.castSucc (diffusivity i)

theorem diff_detectors (m : MeasurableSet A) (a : volume A ≠ ⊤) (L : ℝ) :
    Nonempty (∀ i : Fin 4, Probe A (diffTest L i)) := by
  have j (i : Fin 4) := probe m a (test_mem (diff_cont i) L i.castSucc.castSucc)
  exact ⟨fun i => (j i).some⟩

theorem diff_value (g : Probe A (diffTest L i))
    (h : Chamber d L hi) (y : Isotropic d L hi Y) (ht : t ∈ Icc 0 10) :
    diffSlice A i (Y t) = g.op (Y t) := by
  obtain ⟨U,u,a⟩ := h.full y ht
  have b : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall (0:Space) L → Y t z = 0 := by
    filter_upwards [u,a] with z q n o
    exact q.symm.trans (n o)
  rw [g.apply, diffSlice]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Onset.sections (Lp.memLp (Y t))),
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod b)] with x p q
  exact (read_test (diff_cont i) i.castSucc.castSucc p q).symm

end Inventory

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
