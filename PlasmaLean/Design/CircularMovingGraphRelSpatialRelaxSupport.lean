/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxLocal

/-! # Exact localization of each individual species current -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)


theorem motion_support (ht : t ∈ Icc (0:ℝ) 10) (i : Fin 6) (E : Space) :
    ∀ᵐ z ∂volume, z ∉ collar d.v Λ 13 →
      sample i (velocity (masses i) E) (r.cells t z) = 0 := by
  have k (p : Space) : velocity (masses i) E (-p) = -velocity (masses i) E p := by
    simp [velocity,V,Collision.H]
  filter_upwards [r.clear.clear t ht] with z f h
  obtain ⟨l,u⟩ := collar_iff.mp h
  specialize f l u
  by_cases e : Dilation.back Λ z ∈ core d.v.R d.v.z
  · rw [f.first e,inventory_sample x i t k]
  by_cases o : Dilation.back Λ z ∈ core d.v.S d.v.w
  · rw [f.second o e,inventory_sample y i t k]
  rw [f.outside o,empty_sample]

theorem unchanged (ht : t ∈ Icc (0:ℝ) 10) (i : Fin 6) (E : Space)
    {q : Space → ℝ} (e : EqOn q a (collar d.v Λ 13)) :
    moment i q (velocity (masses i) E) r.cells t =
      moment i a (velocity (masses i) E) r.cells t := by
  apply integral_congr_ae
  filter_upwards [motion_support r ht i E] with z k
  by_cases l : z ∈ collar d.v Λ 13
  · rw [e l]
  rw [k l,mul_zero,mul_zero]

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
