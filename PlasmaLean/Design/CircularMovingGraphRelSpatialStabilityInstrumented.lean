/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityVacuum

/-! # Physical fields and sources for the full perturbed launch class -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts Spatial
variable {ε C₀ : ℝ}

/-- Same fields and distributions, exact Gauss law and sources,
and exterior vacancy, without a pointwise quiet interior. -/
structure Instrumented
    (r : CompleteRun v H x y (chargeUnit ε) 10 pt P P₀ R N Q L s rate Λ tol)
    (W : Set Space) (u : ℝ → Space → Cell)
    (σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)) (B : ℝ) : Prop
    extends r.Certified W u σ where
  gauss : Gauss (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε (Operation.input σ a.p P u).state.charge σ.E
  sources : σ.Sources (Operation.powers a.p P u)
  uniform : σ.Uniform (Operation.powers a.p P u) B
  launch : Fractional tol (scaledInner v (SI.light*Λ)) (scaledOuter v (SI.light*Λ))
    (σ.signals (Operation.powers a.p P u))
  vacuum : ∀ t ∈ Retain.I, ∀ᵐ z,
    z ∉ cthickening (SI.light*13) (scaledOuter v (SI.light*Λ)) → σ.Vacant t z

/-- The common bound precedes the spatial scale, the perturbation and
the choice of the physical trace. -/
theorem instruments (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (pl : Q < L) (h : ∀ i, Measurable (rate i))
    (sg : ∀ d, Sample.Singular d rate) (P : Parameters) (N : ℝ)
    (pm : 0 ≤ P.A+10*N) (he : 0 < ε)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) :
    ∃ B : ℝ, ∀ᶠ Λ : ℝ in atTop, ∀ {P₀ R tol : ℝ} {s : Sensors}
      (r : CompleteRun v H x y (chargeUnit ε) 10 (by norm_num) P P₀ R N Q L s rate Λ tol)
      {u : ℝ → Space → Cell}, Traced r u →
      ∃ σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W), Instrumented r W u σ B := by
  obtain ⟨K₀,_,observations⟩ := CompleteRun.observed b wall ch.measurable pl h (sg L) P N
    (chargeUnit ε)
  obtain ⟨G,D,_,_,pd,representatives⟩ := Spatial.profiles a.p P L pm
  refine ⟨Operation.ceiling P (P.A+10*N) G K₀ (chargeUnit ε) D,?_⟩
  filter_upwards [observations,eventually_gt_atTop 0] with Λ observedΛ pΛ P₀ R tol s r u p
  obtain ⟨f⟩ := representatives p
  obtain ⟨o,ho⟩ := observedΛ r (Dilation.back (SI.light*Λ) ⁻¹' W)
  have cert := r.certify p o ho f pd (sg D)
  have g := r.system_gauss p pm (sg L) he o ho f pd (sg D)
  obtain ⟨a₀,u₀⟩ := Operation.spatial o f pd (sg D) p pm
  refine ⟨system o f pd (sg D) p,cert,g,a₀,u₀,?_,vacant p wall ch (sg L) pΛ pm cert.thermal⟩
  have j := fractional p cert.thermal
  unfold scaledInner scaledOuter at j
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at j
  exact j

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
