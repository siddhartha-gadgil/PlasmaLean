/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonRegion

/-! # Fixed-point comparison in the same physical units and at the same time -/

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

variable {x : Rel.Kernel.Zone w.a c 1} {y : Rel.Kernel.Zone w.a c 0.9}
    {p : Parameters} {P₀ R N Q l M tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun w.v w.H x y perm p P₀ R N Q l s (fun i z => α i/z^3) w.W M Λ tol}

variable (h : Box w D ρ σ (SI.light*Λ) T ε η k C P) (g : w.Protected r)
include h g

theorem magnetic (ht : t ∈ Icc (0:ℝ) 10) {z : Space}
    (hz : z ∈ Dilation.back (SI.light*Λ) ⁻¹' D) :
    z ∈ P t '' (Dilation.back (SI.light*Λ) ⁻¹' core w.v.R w.v.z) ∧
    SI.light*Λ * ‖idealSI w perm (SI.light*Λ) P t z - r.system.B t z‖ ≤
      ‖magneticUnit perm‖ * C * |k| * t := by
  obtain ⟨p,u,d,δ,b,m⟩ := h
  obtain ⟨a,e,_⟩ := b.point p u m ht hz
  refine ⟨a,?_⟩
  rw [idealSI,Pi.smul_apply,kinetic_reference g ht (d hz),← smul_sub,norm_smul,
    mul_left_comm (SI.light*Λ)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left e (norm_nonneg (magneticUnit perm))

theorem stress (o : IsOpen D) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' D), ∀ X Y : Space,
      SI.light*Λ * (r.stressSI t X Y z - pressure P t z * ⟪X,Y⟫) =
      512696.52288 * coefficient (Homology.a (k/(SI.light*Λ)) t) * k * t * ⟪X,Y⟫ := by
  obtain ⟨u,q,d,δ,b,m⟩ := h
  have e := (g.balanced t ht).2.2.2
  have md : MeasurableSet (Dilation.back (SI.light*Λ) ⁻¹' D) := by
    exact o.measurableSet.preimage (by unfold Dilation.back; fun_prop)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset d e,ae_restrict_mem md] with z a hz X Y
  rw [a X Y,← sub_mul,← mul_assoc,(b.point u q m ht hz).2.2.2]

end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
