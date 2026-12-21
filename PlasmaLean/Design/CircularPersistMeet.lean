/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistActionSign
public import PlasmaLean.Design.CircularPersistHomotopy
public import PlasmaLean.Design.CircularPersistSubstitution

/-! # Equal weighted action forces an intersection of increasing graphs -/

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

variable {Y Z : ℝ → Plane} {f : ℝ → ℝ} {ρ : Plane → ℝ} {r : ℝ}

theorem meet_of_action
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (a : AnalyticOnNhd ℝ ρ (band f r)) (pos : ∀ q ∈ band f r, 0 < ρ q)
    (per : Function.Periodic ρ ((2*π,0):Plane))
    (cy : ContDiff ℝ 1 Y) (cz : ContDiff ℝ 1 Z)
    (dy : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane))
    (dz : ∀ t, Z (t+2*π) = Z t + ((2*π,0):Plane))
    (my : ∀ t, Y t ∈ band f r) (mz : ∀ t, Z t ∈ band f r)
    (py : ∀ t, 0 < deriv (fun s => (Y s).1) t)
    (pz : ∀ t, 0 < deriv (fun s => (Z s).1) t)
    (e : action (primitive ρ f) Y = action (primitive ρ f) Z) :
    ∃ t u, Z t = Y u := by
  let H := fun t => (Y t).1
  let L := fun t => (Z t).1
  have dh (t) : H (t+2*π) = H t + 2*π := congrArg Prod.fst (dy t)
  have dl (t) : L (t+2*π) = L t + 2*π := congrArg Prod.fst (dz t)
  obtain ⟨K,k,dk⟩ := graph_coord cy.continuous.fst dh (strictMono_of_deriv_pos py)
  let A := primitive ρ f
  let G := A ∘ Y ∘ K.symm
  have pa : Function.Periodic A ((2*π,0):Plane) := by
    intro q
    have h (s : ℝ) : ρ (q.1+2*π,s) = ρ (q.1,s) := by simpa using per (q.1,s)
    simp [A,primitive,pf q.1,h]
  have pg : Function.Periodic G (2*π) := by
    intro t
    simp only [G,Function.comp_apply,dk,dy,pa _]
  have ca : ContinuousOn A (band f r) := fun q hq =>
    (primitive_regular af a hq).1.continuousAt.continuousWithinAt
  have cg : Continuous G := (ca.comp_continuous cy.continuous my).comp K.symm.continuous
  have ey (t) : G (H t) = A (Y t) := by simp [G,H,← k t]
  have b := (substitution cg pg (H := L) cz.fst dl).trans
    (substitution cg pg (H := H) cy.fst dh).symm
  simp only [ey] at b
  obtain ⟨t,ht⟩ := integral_hit (cg.comp cz.continuous.fst)
    (ca.comp_continuous cz.continuous mz) (cz.fst.continuous_deriv le_rfl) pz (b.trans e)
  let u := K.symm (L t)
  have eq : (Y u).1 = (Z t).1 := (k u).symm.trans (K.apply_symm_apply _)
  refine ⟨t,u,Prod.ext eq.symm ?_⟩
  have hm : ((Z t).1,(Y u).2) ∈ band f r := by rw [← eq]; exact my _
  apply action_equal a pos (mz t) hm
  rw [show ((Z t).1,(Y u).2) = Y u from Prod.ext eq.symm rfl]
  exact ht.symm

end Persist

end PlasmaLean.Circular.Construction.Flow
