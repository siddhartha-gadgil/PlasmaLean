/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallReference
public import PlasmaLean.Design.CircularWallLocalTest

/-! # Weak tangency of both plasma regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open Stress PhaseData
variable {R z S w : ℝ → ℝ → ℝ} {U V T : Set Space} {Y : Space → Space}

private theorem tangent_mul {ψ : Space → ℝ} {W : Space → Space}
    (tan : TangentTrace R z Y)
    (e : ∀ x ∈ range (torusMap R z), W x = ψ x • Y x) : TangentTrace R z W := by
  intro q
  obtain ⟨v,h⟩ := tan q
  exact ⟨ψ (torusMap R z q) • v,by rw [map_smul,h,e _ (mem_range_self q)]⟩

theorem core_noThrough (d : StackDomains R z S w U V T) (vy : VacuumField U Y)
    (tan : TangentTrace R z Y) : NoThrough (core R z) (coreSet R z) Y := by
  intro ψ reg
  obtain ⟨W,c,k,e⟩ := local_test (coreSet_compact d) vy.isOpen (core_sub d) vy reg
  have tw := tangent_mul (ψ := ψ) (W := W) tan (fun x h => (e x (Or.inr h)).1)
  exact (setIntegral_congr_fun d.oi.measurableSet (fun x h =>
    (e x (Or.inl (subset_closure h))).2.symm)).trans (core_div d.inner d.oi d.ci c k tw)

theorem shell_noThrough (d : StackDomains R z S w U V T) (vy : VacuumField V Y)
    (ti : TangentTrace R z Y) (to' : TangentTrace S w Y) :
    NoThrough (core S w \ core R z) (shellSet R z S w) Y := by
  intro ψ reg
  obtain ⟨W,c,k,e⟩ := local_test (shellSet_compact d) vy.isOpen (shell_sub d) vy reg
  have a := tangent_mul (ψ := ψ) (W := W) ti (fun x h => (e x (Or.inl (Or.inr h))).1)
  have b := tangent_mul (ψ := ψ) (W := W) to' (fun x h => (e x (Or.inr h)).1)
  have int : IntegrableOn (fieldDiv W) (core S w) :=
    ((QSRank.continuous_fieldDiv c).continuousOn.integrableOn_compact d.co).mono_set subset_closure
  have eq : EqOn (fun x => fderiv ℝ ψ x (Y x)) (fieldDiv W) (core S w \ core R z) :=
    fun x h => (e x (Or.inl (Or.inl ⟨subset_closure h.1,h.2⟩))).2.symm
  rw [setIntegral_congr_fun (d.oo.measurableSet.diff d.oi.measurableSet) eq,
    setIntegral_sdiff d.oi.measurableSet int d.nested,core_div d.outer d.oo d.co c k b,
    core_div d.inner d.oi d.ci c k a,sub_zero]

end Persist

end PlasmaLean.Circular.Construction.Flow
