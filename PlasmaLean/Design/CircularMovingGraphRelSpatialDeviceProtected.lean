/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDeviceLaunch

/-! # Exact magnetic surfaces and actual plasma stress during operation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace


namespace Device

variable {tol : ℝ}

variable {τ b c ε : ℝ} (d : Device τ b)

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

/-- The launch and each later time slice share the fixed pair. Only the
open core is asserted to remain in exact equilibrium after release. -/
structure Protected (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol) : Prop where
  undisturbed : r.Undisturbed
  positive : 0 < Λ
  launch : d.Launch ε Λ (r.system.B 0) positive
  clear : d.pair.Clear (SI.light*Λ)
  transform : ∀ t ∈ Retain.I, ∀ φ ψ : ℝ,
    let D := SI.light*Λ
    EmbeddedCurrentFreeTransform (permeability ε) (r.system.B t)
      {⟨D • d.pair.R,D • d.pair.z,d.u₁.ι,φ⟩,⟨D • d.pair.S,D • d.pair.w,d.u₂.ι,ψ⟩} 0 (1/3)
  balanced : ∀ t ∈ Retain.I,
    let U := quietCore d.v (SI.light*Λ)
    EqOn (r.system.E t) 0 U ∧
    VacuumField U (r.system.B t) ∧
    Equilibrium U (permeability ε) (fun _ => 512696.52288) (r.system.B t) ∧
    ∀ᵐ z ∂volume.restrict U, ∀ X Y, r.stressSI t X Y z = 512696.52288*⟪X,Y⟫
  unique : ∀ t ∈ Retain.I, ∀ F : Space → Space,
    let U := quietCore d.v (SI.light*Λ)
    ContinuousOn F U → F =ᵐ[volume.restrict U] r.system.B t → EqOn F (r.system.B t) U

theorem protection (he : 0 < ε) (pl : 0 < Λ) (k : r.Undisturbed)
    (u : d.pair.Clear (SI.light*Λ)) : d.Protected r :=
  ⟨k,pl,d.launch he pl k.1,u,fun _ ht => u.persist he pl k ht,
    fun _ ht => k.core_balance d.vac pl ht,fun _ ht _ => k.unique d.vac pl ht⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
