/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticOuter

/-! # Necessary launch inequalities independent of the sufficient threshold -/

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

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}

/-- Magnitude of the physical inner-sheet current in reference units. -/
def innerCurrent (d : Device τ b) (φ : ℝ) :=
  |meridional (torusMap d.v.R d.v.z) d.v.G φ / pulsePermeability|

/-- Dilation cancels out of the launch current ratio. -/
theorem RelativeDesign.launch (design : RelativeDesign d h ε η Λ)
    (he : 0 < ε) (φ : ℝ) :
    innerCurrent d φ < η * |linked d.v d.H pulsePermeability| := by
  have l := mul_pos light_pos design.scale
  have k := div_pos l (magnetic_positive he)
  have u := (design.inner φ).2
  rw [Amplitude.period he l (Amplitude.traces d.wall).1,abs_mul,abs_of_pos k,
    linkedSI,abs_mul,abs_of_pos k,mul_left_comm η] at u
  exact (mul_lt_mul_iff_right₀ k).mp u

/-- Every relative design has a strictly positive tolerance. -/
theorem RelativeDesign.positive (design : RelativeDesign d h ε η Λ) : 0 < η := by
  have b := (design.inner 0).1.trans (design.inner 0).2
  exact pos_of_mul_pos_left b design.denominator.le

/-- A single point on the outer trace detects all the launch
inequalities simultaneously. No tuning or geometric comparison
hypothesis enters this necessary statement. -/
theorem RelativeDesign.detect (design : RelativeDesign d h ε η Λ) (he : 0 < ε) :
    ∃ u : AnglePoint, ∀ φ : ℝ, innerCurrent d φ < η * (d.l * |outerPeriod d u|) := by
  obtain ⟨u,e⟩ := linked_exact d
  refine ⟨u,fun φ => ?_⟩
  have k := design.launch he φ
  rw [e,abs_mul,abs_of_pos d.wall.pressure.1] at k
  exact k

/-- At a given field target, bounded normalized trace forces a
proportional reduction in the inner period as the requested
fraction decreases. This conclusion uses only the definition of a
relative design and the protected field floor. -/
theorem MagneticTube.necessary (tube : MagneticTube d r Λ)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (he : 0 < ε) (design : RelativeDesign d h ε η Λ)
    (bound : ∀ q, |outerPeriod d q| ≤ A)
    (u : run.Undisturbed) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10)
    (z : Space) (hz : z ∈ axisTube r Λ) (φ : ℝ) :
    magneticUnit ε * innerCurrent d φ < 2 * η * A * ‖run.system.B t z‖ := by
  obtain ⟨q,k⟩ := design.detect he
  have p := magnetic_positive he
  have a := d.wall.pressure.1
  have b := design.positive
  have c := (abs_nonneg _).trans (bound q)
  have v : magneticUnit ε * (d.l/2) < ‖run.system.B t z‖ := by
    rw [(u.2 t ht z (tube.quiet hz).2).2,norm_smul,Real.norm_of_nonneg p.le]
    exact mul_lt_mul_of_pos_left (tube.lower z hz) p
  calc
    _ < magneticUnit ε * (η * (d.l * |outerPeriod d q|)) :=
      mul_lt_mul_of_pos_left (k φ) p
    _ ≤ magneticUnit ε * (η * (d.l * A)) := by gcongr; exact bound q
    _ = 2 * η * A * (magneticUnit ε * (d.l/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left v.le (by positivity)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
