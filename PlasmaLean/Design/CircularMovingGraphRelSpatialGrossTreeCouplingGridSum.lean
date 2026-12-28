/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridReadout

/-! # Summation of local occupation error estimates over laboratory meshes -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {f q : Marked → ℝ} {C : ℝ}

/-- The half-open window convention counts each marked state exactly
once when adjoining two successive laboratory intervals. -/
theorem during_add (k : Integrable f Q) (j : r ≤ s) (h : s ≤ t) :
    (∫ z in during r t, f z ∂Q) =
      (∫ z in during r s, f z ∂Q) + ∫ z in during s t, f z ∂Q := by
  have e : during r t = during r s ∪ during s t := by
    change (fun z : Marked => z.2.1) ⁻¹' Ioc r t = _
    rw [← Ioc_union_Ioc_eq_Ioc j h,preimage_union]
    rfl
  have d : Disjoint (during r s) (during s t) := Set.disjoint_left.mpr
    fun _ a b => b.1.not_ge a.2
  rw [e,setIntegral_union d (measurable_during s t) k.integrableOn k.integrableOn]

/-- A common estimate on every mesh subinterval sums without loss. -/
theorem mesh_bound (k : Integrable f Q) (l : Integrable q Q) (u : ∀ᵐ z ∂Q, z ∈ during 0 10)
    (r : ∀ j < 10*(n+1),
      (∫ z in during (instant (tick n j)) (instant (tick n (j+1))), f z ∂Q) ≤
        C * ∫ z in during (instant (tick n j)) (instant (tick n (j+1))), q z ∂Q) :
    (∫ z, f z ∂Q) ≤ C * ∫ z, q z ∂Q := by
  have h (j : ℕ) (m : j ≤ 10*(n+1)) :
      (∫ z in during 0 (instant (tick n j)), f z ∂Q) ≤
        C * ∫ z in during 0 (instant (tick n j)), q z ∂Q := by
    induction j with
    | zero => simp [during]
    | succ j ih =>
      have a : 0 ≤ instant (tick n j) := (tick n j).property.1
      have b := instant_le.mpr (tick_step (j:=j) m).1
      rw [during_add k a b,during_add l a b,mul_add]
      exact add_le_add (ih (Nat.le_of_succ_le m)) (r j m)
  have v := h _ le_rfl
  rwa [tick_end,Measure.restrict_eq_self_of_ae_mem u] at v

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
