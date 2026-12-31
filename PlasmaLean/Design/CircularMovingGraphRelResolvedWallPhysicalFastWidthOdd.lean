/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeLaunch
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicProducts

/-! # Parity of the matched dipole at fixed pressure and stress -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

/-- The angular linear term changes sign under momentum reversal. -/
theorem mirror (b : Matched.Seed) (d l N : ℝ) (v : Space) (c : Slots → ℝ)
    (a : Slots → Space) (p : Space) :
    Layer.density b.packet d l N v c a p + Layer.density b.packet d l N v c a (-p) =
      2 * Layer.density b.packet d l N 0 c a p := by
  have k : b.packet.f (-(l⁻¹ • p)) = b.packet.f (l⁻¹ • p) :=
    Isotropic.radial_density b.spherical b.packet.c b.packet.k
      (fun g m _ => b.packet.eval g m.measurable) _ _ (norm_neg _)
  simp only [Layer.density,smul_neg,k,shape,Layer.tensor,tracefree,inner_neg_right,
    inner_zero_left,norm_neg,neg_sq]
  ring

theorem parity (m : Mixture) (q l P : ℝ) (j : Space) (s : Space →ₗ[ℝ] Space)
    (i : Fin 6) (p : Space) :
    (m.profile q l P j s).val (i,p) + (m.profile q l P j s).val (i,-p) =
      2 * (m.profile q l P 0 s).val (i,p) := by
  fin_cases i <;> simp only [Mixture.profile,Mixture.modulate,Densities.val,
    Moments.deuteron,Moments.electron,smul_zero]
  · exact mirror m.D _ _ _ _ _ _ _
  · exact mirror m.T _ _ _ _ _ _ _
  · exact mirror m.E _ _ _ _ _ _ _
  all_goals simp

theorem affine (m : Mixture) (q l P : ℝ) (j : Space) (s : Space →ₗ[ℝ] Space)
    (k : ℝ) (p : Species.Momentum) :
    (m.profile q l P (k • j) s).val p = (m.profile q l P 0 s).val p +
      k * ((m.profile q l P j s).val p - (m.profile q l P 0 s).val p) := by
  rcases p with ⟨i,p⟩
  fin_cases i <;> simp [Mixture.profile,Mixture.modulate,Densities.val,Moments.deuteron,
    Moments.electron,Layer.density,shape,real_inner_smul_left] <;> ring

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
