/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticMaximum

/-! # Field requirements for every covered relative design -/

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
open scoped ContDiff ENNReal

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

open Real CoilControl.SmoothBoundary Fields.QSRank

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}

variable {κ : ℝ≥0} {ρ M : ℝ}

theorem periodFactor_nonneg (κ : ℝ≥0) : 0 ≤ periodFactor κ := by
  unfold periodFactor
  have := pulsePermeability_pos
  positivity

/-- A necessary outer field test. The full torus may be parametrized
arbitrarily badly. The only geometric control required is the
Lipschitz covering square, with its amplitude-independent constant.
The point witnessing this bound works for every meridian. -/
theorem Shape.launch_requirement (sh : Shape κ ρ d.v d.H)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (init : run.Canonical) (design : RelativeDesign d h ε η Λ) :
    ∃ q : AnglePoint, ∀ φ,
      magneticUnit ε * innerCurrent d φ <
        η * periodFactor κ * ‖run.system.B 0 ((SI.light*Λ) • torusMap d.v.S d.v.w q)‖ := by
  obtain ⟨q,p,upper⟩ := outer_max d
  refine ⟨q,fun φ => ?_⟩
  rw [outer_launch run he design.scale init]
  have u := (design.launch he φ).trans_le
    (mul_le_mul_of_nonneg_left (sh.linked_upper d p upper) design.positive.le)
  exact (mul_lt_mul_of_pos_left u (magnetic_positive he)).trans_eq (by ring)

/-- An SI field ceiling forces a small inner-sheet current in every
covered relative design. No bound on normalized strength, accuracy of
the sufficient threshold, or protected tube is needed. -/
theorem Shape.launch_ceiling (sh : Shape κ ρ d.v d.H)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (init : run.Canonical) (design : RelativeDesign d h ε η Λ)
    (cap : ∀ q, ‖run.system.B 0 ((SI.light*Λ) • torusMap d.v.S d.v.w q)‖ ≤ M) (φ : ℝ) :
    magneticUnit ε * innerCurrent d φ < η * periodFactor κ * M := by
  obtain ⟨q,w⟩ := sh.launch_requirement run he init design
  exact (w φ).trans_le (mul_le_mul_of_nonneg_left (cap q)
    (mul_nonneg design.positive.le (periodFactor_nonneg κ)))

/-- A normalized outer ceiling transfers the winding requirement to
the interior, throughout the pulse. No bound on the shape derivative
of the original torus parametrization is involved. -/
theorem Shape.core_requirement (sh : Shape κ ρ d.v d.H)
    (tube : MagneticTube d r Λ)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (u : run.Undisturbed) (design : RelativeDesign d h ε η Λ)
    (pm : 0 < M) (upper : ∀ q, ‖d.F q‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) (z : Space) (hz : z ∈ axisTube r Λ) (φ : ℝ) :
    magneticUnit ε * innerCurrent d φ <
      2 * η * periodFactor κ * M * ‖run.system.B t z‖ := by
  have low := (design.launch he φ).trans_le
    (mul_le_mul_of_nonneg_left (sh.linked_upper d pm upper) design.positive.le)
  have a : magneticUnit ε * (d.l/2) < ‖run.system.B t z‖ := by
    rw [(u.2 t ht z (tube.quiet hz).2).2,norm_smul,
      Real.norm_of_nonneg (magnetic_positive he).le]
    exact mul_lt_mul_of_pos_left (tube.lower z hz) (magnetic_positive he)
  have k := periodFactor_nonneg κ
  have p := design.positive
  refine (mul_lt_mul_of_pos_left low (magnetic_positive he)).trans_le ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left a.le
    (show 0 ≤ 2 * η * periodFactor κ * M by positivity))

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
