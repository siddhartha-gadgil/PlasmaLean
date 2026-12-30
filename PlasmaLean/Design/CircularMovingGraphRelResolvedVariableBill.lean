/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableMoments

/-! # One comparison theorem for angular costs with an arbitrary field envelope -/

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

def bill (y : SI.System W) (A : Set Space) (i : Fin 4)
    (b₀ b₁ b₂ b₃ : ℝ) (f : Gross.Tree.Kinetic.State → ℝ) (s : Gross.Tree.Kinetic.State) :=
  b₀ * keep A (weighted y i 0) s + b₁ * keep A (weighted y i 1) s +
    b₂ * keep A (weighted y i 2) s + b₃ * f s

theorem compare (reg : Cuts.Regular D) (m : MeasurableSet A) (i : Fin 4)
    {f g : Gross.Tree.Kinetic.State → ℝ}
    (k : Integrable f (occupied D y i 0 10)) (l : Integrable g (occupied D y i 0 10))
    (b : ∀ᵐ s ∂occupied D y i 0 10, g s ≤ bill y A i b₀ b₁ b₂ b₃ f s) :
    (∫ s, g s ∂occupied D y i 0 10) ≤
      b₀ * total D y A i 0 + b₁ * total D y A i 1 + b₂ * total D y A i 2 +
      b₃ * ∫ s, f s ∂occupied D y i 0 10 := by
  have j₀ := (keep_int m (weighted_int reg y i 0)).const_mul b₀
  have j₁ := (keep_int m (weighted_int reg y i 1)).const_mul b₁
  have j₂ := (keep_int m (weighted_int reg y i 2)).const_mul b₂
  have j₃ := k.const_mul b₃
  refine (integral_mono_ae l (((j₀.add j₁).add j₂).add j₃) b).trans_eq ?_
  refine (integral_add ((j₀.add j₁).add j₂) j₃).trans ?_
  refine Eq.trans (congrArg (· + _) (integral_add (j₀.add j₁) j₂)) ?_
  refine Eq.trans (congrArg (fun v => v + _ + _) (integral_add j₀ j₁)) ?_
  rw [integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul]
  rfl

theorem localized (reg : Cuts.Regular D) (m : MeasurableSet A) (i : Fin 4)
    (p : Gross.Tree.Kinetic.Process D y i P) (l : u ∈ tests y i)
    (pa : 0 < a)
    (j : ∀ᵐ z ∂P, z ∈ E →
      ∃ t ∈ Icc (z first).1 (z last).1 ∩ I, u.1 (travel z t) ≤ a)
    (b : ∀ᵐ s ∂occupied D y i 0 10,
      Maximal.collarCost y i u a s ≤ charge B ℓ y A i b₀ b₁ b₂ b₃ s)
    (k : Integrable (keep A (fun z => ‖Magnetic.mismatch B ℓ y i z‖)) (occupied D y i 0 10)) :
    P.real E ≤ (incoming D y i 0 10).real {s | u.1 s < 4*a} +
      (b₀ * total D y A i 0 + b₁ * total D y A i 1 + b₂ * total D y A i 2 +
        b₃ * exposure B ℓ D y A i) := by
  rw [charge_eq] at b
  exact (Maximal.localized reg p l pa j).trans <| add_le_add le_rfl
    (compare reg m i (b₀:=b₀) (b₁:=b₁) (b₂:=b₂) (b₃:=b₃)
      k (Maximal.cost_integrable reg l a) b)

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
