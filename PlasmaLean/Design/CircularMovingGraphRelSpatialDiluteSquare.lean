/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteExterior
public import PlasmaLean.Design.CircularMovingGraphExteriorDilation

/-! # Transport a mean-square estimate into the physical volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


variable {k D K V ε : ℝ} {W : Set Space}

/-- Vacuum-normalized physical field, evaluated at a single slice. -/
def reduced (k : ℝ) (X : Space → Space) : Space → Space :=
  fun z => k⁻¹ • X (back k z)

theorem integral_reduced (p : 0 < k) (m : MeasurableSet W) (X : Space → Space) :
    (∫ z in region k W, ‖reduced k X z‖^2) = k * ∫ z in W, ‖X z‖^2 := by
  simp only [reduced,norm_smul,mul_pow,Real.norm_of_nonneg (inv_nonneg.mpr p.le)]
  rw [integral_const_mul,spatial p m (fun z => ‖X z‖^2),smul_eq_mul]
  field_simp

structure AverageSquare (W : Set Space) (V η : ℝ) (X : Space → Space) : Prop where
  integrable : MemLp X 2 (volume.restrict W)
  lt : (∫ z in W, ‖X z‖^2) < V * η

theorem square_reduced {X : Space → Space} (p : 0 < k) (u : 1 ≤ k) (pd : 0 < D)
    (m : MeasurableSet W) (s : SquareBound W D K X)
    (e : K / D < V*ε) (pos : 0 ≤ V*ε) :
    AverageSquare (region k W) (k^3*(D^3*V)) ε (reduced k X) := by
  refine ⟨(Dilation.memLp_back p m s.1).const_smul k⁻¹,?_⟩
  rw [integral_reduced p m]
  have h := (div_lt_iff₀' (by positivity : 0 < D^3)).mp (s.2.trans_lt e)
  refine (mul_lt_mul_of_pos_left h p).trans_le ?_
  have l : k ≤ k^3 := by simpa using pow_le_pow_right₀ u (show (1:ℕ) ≤ 3 by decide)
  exact (mul_le_mul_of_nonneg_right l (mul_nonneg (by positivity : 0 ≤ D^3) pos)).trans_eq (by ring)

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
