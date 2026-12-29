/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonStress

/-! # Two whole-vessel errors with the same motion and the same launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

namespace Bulk

variable {x : Rel.Kernel.Zone w.a c 1} {y : Rel.Kernel.Zone w.a c 0.9}
    {p : Parameters} {P₀ R N Q l M tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun w.v w.H x y perm p P₀ R N Q l s (fun i z => α i/z^3) w.W M Λ tol}

variable {U B₀ E₀ Z : ℝ}

def Compared (r : MeteredRun w.v w.H x y perm p P₀ R N Q l s
    (fun i z => α i/z^3) w.W M Λ tol) (Q' : ℝ → Space ≃ₜ Space) (B Z : ℝ) :=
  let L := SI.light*Λ
  let W := Dilation.back L ⁻¹' w.W
  ∀ t ∈ Icc (0:ℝ) 10,
    MeteredRun.SquareBound W L B (magneticError r Q' t) ∧
    ∀ X Y : Space, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → MeteredRun.SquareBound W L Z (stressError r Q' t X Y)

/-- The reference movement is chosen before the physical scale. -/
structure Joint (w : Device τ b) (D : Set Space) (ρ σ T ε η k C U L : ℝ)
    (Q : ℝ → Space ≃ₜ Space) : Prop where
  interior : Box w D ρ σ L (L*T) (L^3*ε) ((1+L)*η) k C Q
  travel : ∀ t ∈ Icc (0:ℝ) 10, ∀ x ∈ closure D, Q t (L • x) - L • x = (k*t) • x
  reference : ∃ (P : ℝ → Space ≃ₜ Space) (a : 0 < L),
    Homology.Pulse w ρ σ T ε η k P ∧ Q = path a P ∧
    ∀ t ∈ Icc (0:ℝ) 10,
      MeteredRun.SquareBound (Dilation.back L ⁻¹' w.W) L U (change w L P t)

theorem Joint.compare (h : Joint w D ρ σ T ε η k C U (SI.light*Λ) P)
    (f : r.FieldBound E₀ B₀) (m : r.PressureBound Z) :
    Compared r P (2*(B₀ + ‖magneticUnit perm‖^2*U)) (2*(Z+U)) := by
  obtain ⟨A,a,_,rfl,u⟩ := h.reference
  intro t ht
  exact ⟨field_comparison a f ht (u t ht),
    fun _ _ hx hy => stress_comparison a m ht (u t ht) hx hy⟩

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
