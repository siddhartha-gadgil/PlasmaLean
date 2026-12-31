/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialMoments
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialConvex

/-! # Uniform scalar bounds and spherical symmetry -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


theorem scalar_bounds {f : Space → ℝ} {M : ℝ} (h : Split f)
    (b : ∀ p, f p ∈ Icc (0:ℝ) M) (p : Space) :
    part .scalar f p ∈ Icc (0:ℝ) M := by
  let g := f + (fun u => (-1:ℝ)*part .dipole f u)
  have eq (u) : g u = (f u + f (-u))/2 := by
    simp only [g,Pi.add_apply,part,Angular.odd]
    ring
  have ev (u) : g (-u) = g u := by rw [eq,eq,neg_neg,add_comm]
  have r (u) : g u ∈ Icc (0:ℝ) M := by
    rw [eq]
    exact ⟨by linarith only [(b u).1,(b (-u)).1],by linarith only [(b u).2,(b (-u)).2]⟩
  have t : part .scalar g = part .scalar f := by
    change part .scalar (f + (fun _ => (-1:ℝ)) * part .dipole f) = _
    rw [part_add,part_mul (fun _ _ _ => rfl), (h .dipole).project]
    simp
  rw [← t]
  exact (Onset.Exposure.scalar_cap (h.add ((h .dipole).split.left (-1))) ev r p).1

variable {a : Preparation} {c e R C K : ℝ} {Ω : Set Space}
    {x : Zone a c 1} {D : Data}


theorem density_inv {ι : Type} [Fintype ι] {μ : Measure Space} (F : Packet μ)
    (h : Invariant F.f) (d l N : ℝ) (a : Space) (c : ι → ℝ) (b : ι → Space) :
    Invariant (part .scalar (Layer.density F d l N a c b)) := by
  rw [density_scalar _ h]
  intro p q j
  simp only [h (l⁻¹ • p) (l⁻¹ • q) (by rw [norm_smul,norm_smul,j])]

theorem spherical (x : Zone a c 1) (e : ℝ) (D : Data) (z : Space) (i : Fin 6) :
    Invariant (piece x e D .scalar i z) := by
  unfold piece
  fin_cases i <;> simp only [launch,Mixture.profile,Mixture.modulate,Densities.val]
  · exact density_inv (calibrated x).D.packet (deuterium x) _ _ _ _ _ _
  · exact density_inv (calibrated x).T.packet (tritium x) _ _ _ _ _ _
  · exact density_inv (calibrated x).E.packet (electrons x) _ _ _ _ _ _
  all_goals
    change Invariant (part .scalar 0)
    rw [(pure_zero .scalar).project]
    simp [Invariant]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
