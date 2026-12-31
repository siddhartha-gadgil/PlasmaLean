/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBudget

/-! # A uniform mean-square Lorentz force estimate on the full occupation law -/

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
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {Z : Set Space} {s : SI.System Z} {N : ℝ}

/-- Weighting field energy by the local active density costs just the
density ceiling. The same estimate applies on any closed spatial strip. -/
theorem weighted_square (reg : Cuts.Regular D) (cl : IsClosed U) (s : SI.System Z) (i : Fin 4)
    (n : ∀ᵐ z ∂Occupation.Variable.slab D U, number s i z ≤ N) :
    Integrable (pull U (fieldSquare 0 1 s U)) (occupied D s i 0 10) ∧
    (∫ z, pull U (fieldSquare 0 1 s U) z ∂occupied D s i 0 10) ≤
      fieldIntegral 0 1 D s U * N := by
  have m := fieldSquare_meas (B:=0) (ℓ:=1) s cl.measurableSet continuousOn_const
  have p (z) : 0 ≤ fieldSquare 0 1 s U z := by unfold fieldSquare; positivity
  have c := (square_int (B:=0) (ℓ:=1) reg cl s continuousOn_const).mul_const N
  have b : ∀ᵐ z ∂Occupation.Variable.slab D U, fieldSquare 0 1 s U z * number s i z ≤
      fieldSquare 0 1 s U z * N :=
    n.mono fun z hz => mul_le_mul_of_nonneg_left hz (p z)
  have a : Integrable (fun z => fieldSquare 0 1 s U z * number s i z) (Occupation.Variable.slab D U) := by
    refine c.mono' (m.mul (number_meas s i)).aestronglyMeasurable ?_
    filter_upwards [b] with z hz
    exact (Real.norm_of_nonneg (mul_nonneg (p _) (number_nonneg _ _ _))).trans_le hz
  refine ⟨pull_int reg cl.measurableSet s i m p a,?_⟩
  rw [pull_integral reg cl.measurableSet s i m p,fieldIntegral,← integral_mul_const]
  exact integral_mono_ae a c b

/-- Pointwise comparison to squared field amplitude times the squared
charge factor, with relativistic velocity bounded by light speed. -/
theorem lorentz_sq (s : SI.System Z) (i : Fin 4) (z : Gross.Tree.Kinetic.State) :
    ‖lorentz s i z‖^2 ≤
      (Collar.coupling i)^2 * (2 * pull univ (fieldSquare 0 1 s univ) z) := by
  have h := forceRoot_cap 0 1 s i z (mem_univ _) (SI.speed_le i z.2.2)
  have q := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [forceRoot_sq,show speedFactor SI.light = 2 by
    rw [speedFactor,div_self light_pos.ne']; norm_num] at q
  change ‖(Collar.coupling i) • (s.E z.1 z.2.1 + cross (SI.speed i z.2.2)
    (s.B z.1 z.2.1))‖^2 ≤ _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa [pull,keep,Magnetic.mismatch] using q

/-- The integrable squared force is bounded directly via the field
energy and a density ceiling, with no total path mass factor. -/
theorem square_energy (reg : Cuts.Regular D) (s : SI.System Z) (i : Fin 4)
    (n : ∀ᵐ z ∂Occupation.Variable.slab D univ, number s i z ≤ N) :
    Integrable (fun z => ‖lorentz s i z‖^2) (occupied D s i 0 10) ∧
      (∫ z, ‖lorentz s i z‖^2 ∂occupied D s i 0 10) ≤
        (Collar.coupling i)^2 * (2 * (WallBudget.energy D s * N)) := by
  obtain ⟨a,b⟩ := weighted_square reg isClosed_univ s i n
  have j := (a.const_mul 2).const_mul ((Collar.coupling i)^2)
  have k : Integrable (fun z => ‖lorentz s i z‖^2) (occupied D s i 0 10) := by
    refine j.mono' ((lorentz_meas s i).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le (lorentz_sq _ _ _)
  refine ⟨k,(integral_mono k j (lorentz_sq s i)).trans ?_⟩
  rw [integral_const_mul,integral_const_mul,← WallBudget.energy_eq reg]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by norm_num)) (sq_nonneg _)

/-- Launch-only bound for the integrated squared Lorentz acceleration. -/
def forceSq (b : Family J x (Spatial.chargeUnit ε) M 10) (S : ℝ → Ray.MatrixField)
    (w Λ L : ℝ) (i : Fin 4) :=
  (Collar.coupling i)^2 * (2 * (energy x J ε w Λ S * (10^20 * phaseCap b.P b.N L)))

/-- All rates disappear from the physical second-moment bound. -/
theorem Global.square {r : Measurement d} {s : SI.System univ} (g : Global r s)
    (reg : Cuts.Regular D) (n : ∀ i, 0 ≤ α i) (i : Fin 4) :
    Integrable (fun z => ‖lorentz s i z‖^2) (occupied D s i 0 10) ∧
    (∫ z, ‖lorentz s i z‖^2 ∂occupied D s i 0 10) ≤ forceSq b S w Λ L i := by
  obtain ⟨j,k⟩ := square_energy reg s i (ae_of_all _ (g.number i))
  have p := (number_nonneg s i (0,0)).trans (g.number i (0,0))
  exact ⟨j,k.trans <| mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (g.energy_le D n) p) (by norm_num)) (sq_nonneg _)⟩

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
