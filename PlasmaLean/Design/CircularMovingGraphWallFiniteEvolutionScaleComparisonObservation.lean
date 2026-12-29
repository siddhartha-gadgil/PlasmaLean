/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonBoth

/-! # Eulerian observation of the two advected plasma traces -/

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

variable {Φ : Space ≃ₜ Space} {x : Space}

abbrev Values := Space × ℝ

def equilibrium (w : Device τ b) (x : Space) : Values :=
  (w.v.field w.H x,w.v.pressure 512696.52288 461426.870592 x)

def transported (w : Device τ b) (Φ : Space ≃ₜ Space) (y : Space) : Values :=
  (pushField Φ (w.v.field w.H) y,
    w.v.pressure 512696.52288 461426.870592 (Φ.symm y) * density Φ y ^ ((4:ℝ)/3))

def variation (w : Device τ b) (Φ : Space ≃ₜ Space) : Space → Values :=
  (Plasma w).indicator (transported w Φ - equilibrium w)

theorem equilibrium_one (m : x ∈ Inner w) :
    equilibrium w x = (w.v.F x,512696.52288) := by
  classical
  unfold Inner at m
  simp only [equilibrium,TraceVacuum.field,TraceVacuum.pressure,piecewise_eq_of_mem _ _ _ m]

theorem equilibrium_two (m : x ∈ Plasma w \ Inner w) :
    equilibrium w x = (w.v.G x,461426.870592) := by
  classical
  unfold Inner Plasma at m
  simp only [equilibrium,TraceVacuum.field,TraceVacuum.pressure,
    piecewise_eq_of_notMem _ _ _ m.2,piecewise_eq_of_mem _ _ _ m.1]

theorem transported_one (m : x ∈ Inner w) :
    transported w Φ (Φ x) =
      (pushField Φ w.v.F (Φ x),512696.52288 * density Φ (Φ x) ^ ((4:ℝ)/3)) := by
  have u := congrArg Prod.fst (equilibrium_one m)
  have v := congrArg Prod.snd (equilibrium_one m)
  simp only [equilibrium] at u v
  simp only [transported,pushField,Homeomorph.symm_apply_apply,u,v]

theorem transported_two (m : x ∈ Plasma w \ Inner w) :
    transported w Φ (Φ x) =
      (pushField Φ w.v.G (Φ x),461426.870592 * density Φ (Φ x) ^ ((4:ℝ)/3)) := by
  have u := congrArg Prod.fst (equilibrium_two m)
  have v := congrArg Prod.snd (equilibrium_two m)
  simp only [equilibrium] at u v
  simp only [transported,pushField,Homeomorph.symm_apply_apply,u,v]

theorem transported_zero (e : P 0 = Homeomorph.refl _) (w : Device τ b) :
    transported w (P 0) = equilibrium w := by
  funext x
  simp [transported,equilibrium,e,pushField,density,
    show (⇑(Homeomorph.refl Space)) = id from rfl,
    show (ContinuousLinearMap.id ℝ Space).det = 1 from LinearMap.det_id]

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
