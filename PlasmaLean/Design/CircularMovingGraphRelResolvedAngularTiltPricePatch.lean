/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceLongitude

/-! # Single-valued magnetic potentials in balls centered on a torus patch -/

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

def LocalGauge (K : Plane → Space) (G : Space → Space) (P : Plane → ℝ) (q : Plane) : Prop :=
  HasFDerivAt P ((innerSL ℝ (G (K q))).comp (fderiv ℝ K q)) q

theorem gauge_patch (k : EmbeddedTorus R z) (h : VacuumField Ω G)
    (s : range (Forms.torusMap R z) ⊆ Ω) (p : Periodic P)
    {q : Plane} (a : ∀ᶠ y in 𝓝 q, LocalGauge (Forms.torusMap R z) G P y) :
    ∃ r > (0:ℝ), ∃ f : Space → ℝ,
      (∀ y ∈ ball (Forms.torusMap R z q) r, HasFDerivAt f (innerSL ℝ (G y)) y) ∧
      ∀ t, Forms.torusMap R z t ∈ ball (Forms.torusMap R z q) r → f (Forms.torusMap R z t) = P t := by
  let K := Forms.torusMap R z
  have d : Differentiable ℝ K := k.contDiff_torusMap.differentiable (by norm_num)
  obtain ⟨g,c⟩ := vacuum_ball h (s (mem_range_self q))
  let f := fun y => (P q - g (K q)) + g y
  have t : ∀ᶠ y in 𝓝 (K q), HasFDerivAt f (innerSL ℝ (G y)) y :=
    c.mono fun _ i => i.const_add _
  have e : ∀ᶠ y in 𝓝 q, HasFDerivAt (f ∘ K - P) (0:Plane →L[ℝ] ℝ) y := by
    filter_upwards [a,(d q).continuousAt.eventually t] with y i j
    have b : HasFDerivAt (f ∘ K) ((innerSL ℝ (G (K y))).comp (fderiv ℝ K y)) y :=
      j.comp y (d y).hasFDerivAt
    simpa [K] using b.sub (show HasFDerivAt P _ y from i)
  obtain ⟨u,l,b⟩ := Metric.mem_nhds_iff.mp e
  have eq : ∀ᶠ y in 𝓝 q, f (K y) = P y := by
    filter_upwards [ball_mem_nhds q l] with y i
    have z := (convex_ball q u).is_const_of_fderivWithin_eq_zero
      (f:=f ∘ K - P) (𝕜:=ℝ) (fun _ m => (b m).differentiableAt.differentiableWithinAt)
      (fun _ m => by rw [fderivWithin_of_isOpen isOpen_ball m,(b m).fderiv])
      i (mem_ball_self l)
    simpa [f,sub_eq_zero] using z
  have v : ∀ᶠ y in 𝓝 (K q), HasFDerivAt f (innerSL ℝ (G y)) y ∧
      ∀ i, K i = y → f y = P i := by
    filter_upwards [t,k.patch (s:={y|f (K y) = P y}) eq] with y i j
    refine ⟨i,?_⟩
    intro x h
    obtain ⟨w,b,rfl⟩ := j ⟨x,h⟩
    exact (show f (K w) = P w from b).trans (descend k p _ _ h.symm)
  obtain ⟨r,pr,m⟩ := Metric.mem_nhds_iff.mp v
  exact ⟨r,pr,f,fun _ l => (m l).1,fun _ l => (m l).2 _ rfl⟩

theorem overlap {E : Set Space} (h : IsOpen E) (u : Convex ℝ E)
    {f g : Space → ℝ}
    (a : ∀ y ∈ E, HasFDerivAt f (innerSL ℝ (G y)) y)
    (b : ∀ y ∈ E, HasFDerivAt g (innerSL ℝ (G y)) y)
    {x y : Space} (i : x ∈ E) (j : y ∈ E) (e : f x = g x) : f y = g y := by
  have d (z : Space) (l : z ∈ E) : HasFDerivAt (f-g) (0:Space →L[ℝ] ℝ) z := by
    simpa using (a z l).sub (b z l)
  have w := u.is_const_of_fderivWithin_eq_zero
    (f:=f-g) (𝕜:=ℝ) (fun _ l => (d _ l).differentiableAt.differentiableWithinAt)
    (fun _ l => by rw [fderivWithin_of_isOpen h l,(d _ l).fderiv]) j i
  simpa [e,sub_eq_zero] using w

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
