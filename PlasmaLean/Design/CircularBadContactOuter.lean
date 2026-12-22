/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadContact
public import PlasmaLean.Design.CircularBadTrace

/-! # Contact at the exterior interface of a current-neutral stack -/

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
open scoped Classical

def ContactStack (R z S w : ℝ → ℝ → ℝ) (V : Set Space) (F G : Space → Space)
    (L μ P Q H ν : ℝ) :=
  let K := torusMap S w
  ∃ (δ : ℝ) (W : Space → Space), 0 < δ ∧
    let U := thickening δ (range K)
    StackDomains R z S w domain V U ∧
    VacuumField domain F ∧ VacuumField V (L • G) ∧ VacuumField U (L • W) ∧
    (∀ φ, meridional K (L • W) φ = L*(2*π*0)) ∧
    (∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(Q-H) ∧
      ∃ tr : WindingTrace K (G ∘ K) t ν r 0, ∀ y, W (K y) = tr.X y) ∧
    Equilibrium (core S w ∪ U) μ
      ((core R z).piecewise (fun _ => P) ((core S w).piecewise (fun _ => Q) (fun _ => H)))
      ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W))) ∧
    ∃ q, ∃ lam : ℝ, (L • G) (K q) = lam • (L • W) (K q) ∧ |lam| < 1

theorem stack_contact_outer {S w A c : ℝ → ℝ → ℝ} {V : Set Space} {F W : Space → Space}
    {L μ P Q H ν x : ℝ} (pm : 0 < μ) (hq : H < Q)
    (tor : FieldTorus (L • W) A c x) (zero : ZeroPeriod (torusMap A c) (L • W))
    (stack : ExactStack S w A c V F W L μ P Q H ν 0) :
    ContactStack S w A c V F W L μ P Q H ν := by
  obtain ⟨δ,Y,pd,d,vf,vw,vy,per,⟨t,r,pr,eq,tr,val⟩,balance⟩ := stack
  refine ⟨δ,Y,pd,d,vf,vw,vy,per,⟨t,r,pr,eq,tr,val⟩,balance,?_⟩
  have left := zero_trace d.outer vw.isOpen (fun _ hx => (d.outside hx).1)
    vw (field_line_tangent tor d.outer) zero
  have right := zero_trace d.outer vy.isOpen (fun _ hx => (d.outside hx).2)
    vy (fun y => by
      obtain ⟨s,u,_,h,_⟩ := tr.flow y
      refine ⟨L • (s,u),?_⟩
      change fderiv ℝ (torusMap A c) y (L • (s,u)) = _
      rw [map_smul,h,Pi.smul_apply,val])
    (fun u => (per u).trans (by ring))
  apply trace_contact left right
  intro q
  simp only [Function.comp_apply,Pi.smul_apply,val,norm_smul,mul_pow,tr.jump,
    Real.norm_eq_abs,sq_abs]
  have pos := mul_pos pm (sub_pos.mpr hq)
  nlinarith

end Persist

end PlasmaLean.Circular.Construction.Flow
