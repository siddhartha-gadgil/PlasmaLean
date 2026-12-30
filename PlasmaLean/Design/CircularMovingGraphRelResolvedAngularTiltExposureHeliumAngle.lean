/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumWeight

/-! # Averaging away transverse daughter velocities -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


namespace Helium
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

open Bath (onDirections solidAngle)
open Rel.Mild.Column.Sheet (cov_alpha cov_observe)

theorem beam_cov (R : Space ≃ₗᵢ[ℝ] Space) (f : ℝ → ℝ) (j p q : Space) :
    beam f (R j) (R p,R q) = beam f j (p,q) := by
  have h : probe f (R j) ∘ R = probe f j := by
    funext v
    simp only [probe,Function.comp_apply,kinetic,Average.V,Collision.H,R.norm_map,
      real_inner_smul_left,R.inner_map_map]
  exact (cov_observe R (cov_alpha R) _ (p,q)).trans (by rw [h]; rfl)

theorem beam_neg (f : ℝ → ℝ) (j p q : Space) :
    beam f j (-p,-q) = -beam f j (p,q) := by
  have g : probe f j ∘ LinearIsometryEquiv.neg ℝ = -probe f j := by
    funext v
    change probe f j (-v) = -(probe f j v)
    simp only [probe,kinetic,Average.V,Collision.H,norm_neg,smul_neg,inner_neg_left,mul_neg]
  refine (cov_observe (LinearIsometryEquiv.neg ℝ) (cov_alpha _) _ (p,q)).trans ?_
  rw [g,beam,Local.observe,Local.observe]
  simp only [Pi.neg_apply,integral_neg]

def turn (v : Space) := (ℝ ∙ v).reflection

theorem turn_fixed (p : Space) : turn p p = p :=
  (Submodule.reflection_eq_self_iff p).mpr (Submodule.mem_span_singleton_self _)

theorem turn_inner (p j v : Space) :
    ⟪turn p v,j⟫ = 2 * (⟪p,v⟫ / ‖p‖^2) * ⟪p,j⟫ - ⟪v,j⟫ := by
  rw [turn,Submodule.reflection_singleton_apply,two_smul,inner_sub_left,inner_add_left,
    real_inner_smul_left]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  ring

theorem spin (p q : Space) (o : Direction) :
    Local.alpha (p,q) (onDirections (turn (p+q)) o) =
      turn (p+q) (Local.alpha (p,q) o) := by
  let r := Collision.labFrame (p,q)
  let R := turn (p+q)
  let v := Collision.kstar r.W • (o : Space)
  change r.momentum (Collision.h r.W) (Collision.kstar r.W • R o) =
    R (r.momentum (Collision.h r.W) v)
  have a : R r.P = r.P := turn_fixed _
  have g : ⟪r.P,R v⟫ = ⟪r.P,v⟫ := by
    simpa only [a] using R.inner_map_map r.P v
  rw [← map_smul]
  change r.momentum _ (R v) = _
  rw [Collision.Frame.momentum,Collision.Frame.momentum,map_add,map_smul R _ r.P,a]
  simp only [Collision.Frame.coeff,Collision.Frame.shift,g]

theorem Weight.axial (w : Weight f) (p q j : Space) :
    beam f j (p,q) = (⟪p+q,j⟫ / ‖p+q‖^2) * beam f (p+q) (p,q) := by
  let R := turn (p+q)
  let d := 2 * (⟪p+q,j⟫ / ‖p+q‖^2)
  have h (v : Space) : probe f j (R v) = d * probe f (p+q) v - probe f j v := by
    simp only [probe,Average.V,kinetic,Collision.H,R.norm_map,real_inner_smul_left,d]
    rw [turn_inner,real_inner_comm (p+q) v]
    ring
  have a := (isotropic_preserving R).integral_comp (onDirections R).measurableEmbedding
    (fun o : Direction => probe f j (Local.alpha (p,q) o))
  have b (o : Direction) :
      probe f j (Local.alpha (p,q) (onDirections R o)) =
        d * probe f (p+q) (Local.alpha (p,q) o) - probe f j (Local.alpha (p,q) o) :=
    (congrArg (probe f j) (spin p q o)).trans (h _)
  simp only [b,integral_sub ((w.angle_int (p+q) (p,q)).const_mul d) (w.angle_int j (p,q)),
    integral_const_mul] at a
  change d * beam f (p+q) (p,q) - beam f j (p,q) = beam f j (p,q) at a
  unfold d at a
  linarith only [a]

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
