/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpAngleWindow

/-! # Retaining the outer angle for the exterior equilibrium witness -/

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

def AngledStack (R z S w : ℝ → ℝ → ℝ) (V : Set Space) (F G : Space → Space)
    (L μ P Q H x b : ℝ) :=
  let K := torusMap S w
  ∃ (δ : ℝ) (W : Space → Space), 0 < δ ∧
    let U := thickening δ (range K)
    StackDomains R z S w domain V U ∧
    VacuumField domain F ∧ VacuumField V (L • G) ∧ VacuumField U (L • W) ∧
    (∀ φ, meridional K (L • W) φ = L*(2*π*b)) ∧
    (∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(Q-H) ∧
      ∃ tr : WindingTrace K (G ∘ K) t x r b, ∀ y, W (K y) = tr.X y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖W (K z) - l • G (K z)‖) ∧
    Equilibrium (core S w ∪ U) μ
      ((core R z).piecewise (fun _ => P) ((core S w).piecewise (fun _ => Q) (fun _ => H)))
      ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W)))

theorem angled_stack {R z S w : ℝ → ℝ → ℝ} {V : Set Space} {F G : Space → Space}
    {μ P Q H L x b t r : ℝ}
    (reg : ∀ U, range (torusMap S w) ⊆ U → StackDomains R z S w domain V U)
    (vf : VacuumField domain F) (vg : VacuumField V (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • G) (torusMap R z y))
    (tgo : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = (L • G) (torusMap S w y))
    (pm : 0 < μ)
    (ji : ∀ y, ‖(L • G) (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(P-Q))
    (tr : WindingTrace (torusMap S w) (G ∘ torusMap S w) t x r b)
    (pr : 0 < r) (eq : L^2*t = μ*(Q-H)) (col : tr.HasCollar)
    (gap : ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖tr.X z - l • G (torusMap S w z)‖) :
    AngledStack R z S w V F G L μ P Q H x b := by
  obtain ⟨δ,pd,W,vw,_,val,_⟩ := col
  have d := reg _ (self_subset_thickening pd _)
  refine ⟨δ,W,pd,d,vf,vg,vw.smul L,?_,⟨t,r,pr,eq,tr,val⟩,by simp_rw [val]; exact gap,
    stack_balance d vf vg (vw.smul L) tf tgi tgo ?_ pm ji ?_⟩
  · intro φ
    unfold meridional
    simp_rw [Pi.smul_apply,val]
    exact tr.period L φ
  · intro y
    obtain ⟨s,u,_,h,_⟩ := tr.flow y
    exact ⟨L • (s,u),by rw [map_smul,h,Pi.smul_apply,val]⟩
  intro y
  rw [Pi.smul_apply,Pi.smul_apply,val,norm_smul,norm_smul,mul_pow,mul_pow,tr.jump,
    Real.norm_eq_abs,sq_abs,Function.comp_apply]
  linear_combination 2*eq

end Persist

end PlasmaLean.Circular.Construction.Flow
