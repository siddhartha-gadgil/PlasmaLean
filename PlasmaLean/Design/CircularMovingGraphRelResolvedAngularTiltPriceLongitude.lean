/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceScalar

/-! # Longitude pairing for general embedded positive-radius chart velocities -/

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


namespace Sensor
open Real Forms Contract

namespace Collar
open Design.RationalStellarator Newton
open scoped Manifold

variable {R z S w : ℝ → ℝ → ℝ} {K : Plane → Space} {P : Plane → ℝ}
variable {Ω : Set Space} {G Y : Space → Space} {a b c r s κ ξ η : ℝ}

theorem longitude (d : Differentiable ℝ (Forms.torusMap R z)) (p : ∀ x y, 0 < R x y)
    (q v : Plane) :
    ⟪toroidal (Forms.torusMap R z q),fderiv ℝ (Forms.torusMap R z) q v⟫ = v.2 := by
  let h := fun t : ℝ => q + t • v
  have e : h 0 = q := by simp [h]
  have hd : HasDerivAt h v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q
  have k := (d (h 0)).hasFDerivAt.comp_hasDerivAt _ hd
  have f : HasDerivAt (fun t => (h t).2) v.2 0 :=
    ((hasFDerivAt_snd (𝕜:=ℝ) (p:=h 0)).comp_hasDerivAt _ hd)
  have i := Fields.VacuumBoozer.inner_toroidal_of_hasDerivAt
    (ρ:=fun t => R (h t).1 (h t).2) (ζ:=fun t => z (h t).1 (h t).2) k f (p _ _)
  change ⟪toroidal (Forms.torusMap R z (h 0)),fderiv ℝ (Forms.torusMap R z) (h 0) v⟫ = v.2 at i
  rwa [e] at i

theorem chart_domain (p : ∀ x y, 0 < R x y) (q : Plane) :
    Forms.torusMap R z q ∈ Design.RationalStellarator.domain := by
  have e : r2 (Forms.torusMap R z q) = R q.1 q.2 ^ 2 := by
    simp [r2,Forms.torusMap,cylPoint,mul_pow,← mul_add]
  change 0 < r2 _
  rw [e]
  exact sq_pos_of_pos (p _ _)

theorem vacuum_ball (h : VacuumField Ω G) {x : Space} (s : x ∈ Ω) :
    ∃ f : Space → ℝ, ∀ᶠ y in 𝓝 x, HasFDerivAt f (innerSL ℝ (G y)) y := by
  obtain ⟨r,p,k⟩ := isOpen_iff.mp h.isOpen x s
  let a := h.mono isOpen_ball k
  let W := fun y => innerSL ℝ (G y)
  have d (y) (m : y ∈ ball x r) : HasFDerivAt W
      ((innerSL ℝ).comp (fderiv ℝ G y)) y :=
    (innerSL ℝ).hasFDerivAt.comp y (a.analyticOnNhd y m).differentiableAt.hasFDerivAt
  obtain ⟨f,b⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
    (show DifferentiableOn ℝ W (ball x r) from
      fun y m => (d y m).differentiableAt.differentiableWithinAt) (by
      intro y m i j
      rw [(d y m).fderiv]
      exact inner_apply_symm_of_curlOp_eq_zero (a.curl_eq_zero y m) i j)
  exact ⟨f,(eventually_mem_set.mpr (ball_mem_nhds x p)).mono b⟩

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
