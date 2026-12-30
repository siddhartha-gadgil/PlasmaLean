/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableBill

/-! # Integrability of a localized field error without any vacuum assumption -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

def reference (B : Space → Space) (ℓ : ℝ) (A : Set Space) :=
  A.indicator (fun x => B (ℓ⁻¹ • x))

theorem reference_meas (m : MeasurableSet A)
    (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    Measurable (reference B ℓ A) :=
  c.measurable_piecewise (continuousOn_const (c:=(0:Space))) m

theorem reduced (B : Space → Space) (ℓ : ℝ) (y : SI.System W) (A : Set Space) (i : Fin 4) :
    keep A (fun z => ‖Magnetic.mismatch B ℓ y i z‖) =
    keep A (fun z => ‖(Collar.coupling i)⁻¹ • Gross.Tree.Kinetic.lorentz y i z -
      cross (SI.speed i z.2.2) (reference B ℓ A z.2.1)‖) := by
  funext s
  by_cases j : s.2.1 ∈ A
  · have e : Gross.Tree.Kinetic.lorentz y i s = Collar.coupling i •
        (y.E s.1 s.2.1 + cross (SI.speed i s.2.2) (y.B s.1 s.2.1)) := rfl
    simp only [keep,j,↓reduceIte,Magnetic.mismatch,e,inv_smul_smul₀ (coupling_ne i),
      reference,indicator_of_mem j,← crossBilinear_apply,map_sub,add_sub_assoc]
  simp [keep,j]

theorem mismatch_int (reg : Cuts.Regular D) (m : MeasurableSet A)
    (y : SI.System W) (i : Fin 4)
    (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A)
    {M : ℝ} (b : ∀ x ∈ A, ‖B (ℓ⁻¹ • x)‖ ≤ M) :
    Integrable (keep A (fun z => ‖Magnetic.mismatch B ℓ y i z‖)) (occupied D y i 0 10) := by
  have := occupied_finite reg y i 0 10
  have j : Measurable (fun z : Gross.Tree.Kinetic.State =>
      cross (SI.speed i z.2.2) (reference B ℓ A z.2.1)) :=
    continuous_cross.measurable.comp
      (((SI.speed_smooth i).continuous.measurable.comp measurable_snd.snd).prodMk
        ((reference_meas m c).comp measurable_snd.fst))
  have g := Integrable.of_bound (μ:=occupied D y i 0 10) j.aestronglyMeasurable (SI.light * max M 0)
  have k (x : Space) : ‖reference B ℓ A x‖ ≤ max M 0 := by
    by_cases v : x ∈ A
    · rw [reference,indicator_of_mem v]
      exact (b x v).trans (le_max_left _ _)
    simp [reference,v]
  have f := g (ae_of_all _ fun z => (norm_cross_le _ _).trans
    (mul_le_mul (SI.speed_le i _) (k _) (norm_nonneg _) light_pos.le))
  rw [reduced B ℓ y A i]
  exact keep_int m (((lorentz_int reg y i).smul (Collar.coupling i)⁻¹).sub f).norm

theorem compact_mismatch (reg : Cuts.Regular D) (j : IsCompact A) (y : SI.System W) (i : Fin 4)
    (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    Integrable (keep A (fun z => ‖Magnetic.mismatch B ℓ y i z‖)) (occupied D y i 0 10) := by
  obtain ⟨_,k⟩ := j.exists_bound_of_continuousOn c
  exact mismatch_int reg j.measurableSet y i c k

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
