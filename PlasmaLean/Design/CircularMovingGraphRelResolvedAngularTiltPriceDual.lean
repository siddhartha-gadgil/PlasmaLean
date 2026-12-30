/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceProbe

/-! # Cap potentials with two different longitudinal circulations -/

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

variable {t a : ℝ} {e : Space}

theorem dual (k : EmbeddedTorus R z) (p : ∀ a b, 0 < R a b)
    (tr : WindingTrace (Forms.torusMap R z) (G ∘ Forms.torusMap R z) t ξ r 0)
    {f : Space → ℝ}
    (u : ∀ q, a < ⟪e,Forms.torusMap R z q⟫ →
      HasFDerivAt f (innerSL ℝ (adjusted G c (Forms.torusMap R z q))) (Forms.torusMap R z q)) :
    ∃ U : Plane → ℝ, Periodic U ∧ ∀ q, a < ⟪e,Forms.torusMap R z q⟫ →
      DifferentiableAt ℝ U q ∧ ∀ y,
        fderiv ℝ (Forms.torusMap R z) q y = probe (G (Forms.torusMap R z q)) (tr.X q) →
        fderiv ℝ U q y =
          (tr.c - c) * ⟪tr.X q,probe (G (Forms.torusMap R z q)) (tr.X q)⟫ := by
  let K := Forms.torusMap R z
  let U := fun q => tr.c * f (K q) - c * (tr.F q - tr.c * q.2)
  refine ⟨U,?_,?_⟩
  · constructor
    · intro l y
      have i : K (l+2*π,y) = K (l,y) := by simpa [K] using k.periodicTorus.torusMap_add_θ (l,y)
      simp [U,i,tr.fx]
    intro l y
    have i : K (l,y+2*π) = K (l,y) := by simpa [K] using k.periodicTorus.torusMap_add_φ (l,y)
    simp only [U,i,tr.fu]
    ring
  intro q m
  have dk := k.contDiff_torusMap.differentiable (by norm_num)
  have d := (((u q m).comp q (dk q).hasFDerivAt).const_mul tr.c).sub
    (((tr.af q trivial).differentiableAt.hasFDerivAt.sub
      ((hasFDerivAt_snd (𝕜:=ℝ) (p:=q)).const_mul tr.c)).const_mul c)
  refine ⟨d.differentiableAt,?_⟩
  intro y b
  have l := longitude dk p q y
  rw [b] at l
  rw [show fderiv ℝ U q = _ from d.fderiv]
  simp only [sub_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    ← tr.dual,b,show ContinuousLinearMap.snd ℝ ℝ ℝ y = y.2 from rfl]
  rw [adjusted,Pi.sub_apply,Pi.smul_apply,inner_sub_left,real_inner_smul_left,l]
  have eq := probe_orthogonal (G (Forms.torusMap R z q)) (tr.X q)
  rw [inner_sub_left,sub_eq_zero] at eq
  rw [eq]
  ring

theorem detects (k : EmbeddedTorus R z) (p : ∀ a b, 0 < R a b)
    (u : MarkedSeed (Forms.torusMap R z) (G ∘ Forms.torusMap R z) η b)
    (tr : WindingTrace (Forms.torusMap R z) (G ∘ Forms.torusMap R z) t ξ r 0)
    (gap : ∀ q, ∀ a : ℝ, tr.X q ≠ a • G (Forms.torusMap R z q)) (i : c < tr.c)
    {f : Space → ℝ}
    (h : ∀ q, a < ⟪e,Forms.torusMap R z q⟫ →
      HasFDerivAt f (innerSL ℝ (adjusted G c (Forms.torusMap R z q))) (Forms.torusMap R z q))
    (n : ∃ q, a < ⟪e,Forms.torusMap R z q⟫) :
    ∃ q, ⟪e,probe (G (Forms.torusMap R z q)) (tr.X q)⟫ ≠ 0 := by
  let K := Forms.torusMap R z
  let H := fun q => ⟪e,K q⟫
  have d (q : Plane) : HasFDerivAt H ((innerSL ℝ e).comp (fderiv ℝ K q)) q :=
    (innerSL ℝ e).hasFDerivAt.comp q
      (k.contDiff_torusMap.differentiable (by norm_num) q).hasFDerivAt
  have m : Periodic H := by
    constructor
    · intro x y
      exact congrArg (fun z => ⟪e,z⟫) (by simpa [K] using k.periodicTorus.torusMap_add_θ (x,y))
    intro x y
    exact congrArg (fun z => ⟪e,z⟫) (by simpa [K] using k.periodicTorus.torusMap_add_φ (x,y))
  obtain ⟨U,j,g⟩ := dual k p tr h
  obtain ⟨w,v⟩ := n
  obtain ⟨q,l,z⟩ := cap_critical m j (fun q => (d q).differentiableAt)
    (fun y t => (g y t).1) w v
  obtain ⟨r,b₁,eq⟩ := u.vel q
  have a : G (K q) ≠ 0 := by
    intro zero
    have ew : (η,1) = (0:Plane) := k.immersion q (by simpa [K] using
      (show fderiv ℝ K q (η,1) = 0 from eq.trans (by rw [Function.comp_apply,zero,smul_zero])))
    simpa using congrArg Prod.snd ew
  have q₁ : fderiv ℝ K q (r⁻¹ • (η,1)) = G (K q) := by
    rw [map_smul,eq,inv_smul_smul₀ b₁.ne']
    rfl
  obtain ⟨v,w,_,y,_⟩ := tr.flow q
  obtain ⟨s,u₁⟩ := probe_lift q₁ y
  refine ⟨q,fun t => ?_⟩
  have q₂ := z s (by rw [(d q).fderiv,ContinuousLinearMap.comp_apply,u₁]; exact t)
  rw [(g q l).2 s u₁] at q₂
  exact (mul_ne_zero (sub_ne_zero.mpr i.ne') (probe_nonzero a (gap q))) q₂

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
