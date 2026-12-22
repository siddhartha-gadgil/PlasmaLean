/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTestExtension
public import PlasmaLean.Design.CircularWallTestDescent
public import PlasmaLean.Design.CircularWallStretchSeams

/-! # Pulling physical solenoidality back through the cut chart -/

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

theorem MatchedSeams.flux {P : BoxPoint → Space} (m : MatchedSeams P)
    (cp : ∀ p ∈ cutBox 1, ContDiffAt ℝ 1 P p)
    (nz : ∀ p ∈ cutBox 1, boxJac cartEquiv P p ≠ 0) (inj : InjOn P (openCell 1))
    {Y : Space → Space} (div : ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ y in P '' cutBox 1, fderiv ℝ ψ y (Y y)) = 0)
    {W : BoxPoint → BoxPoint}
    (ref : ∀ p ∈ cutBox 1, fderiv ℝ P p (W p) = boxJac cartEquiv P p • Y (P p)) :
    FluxTests 1 W := by
  intro u ang cu
  obtain ⟨f,val,loc⟩ := m.descend cp nz ang cu
  have cont : ContinuousOn P (cutBox 1) := fun x hx => (cp x hx).continuousAt.continuousWithinAt
  obtain ⟨ψ,reg,supp,eq⟩ := test_extension ((compact_cutBox 1).image_of_continuousOn cont) f loc
  have zero := div ψ reg supp
  have sub : openCell 1 ⊆ cutBox 1 :=
    Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have op : IsOpen (openCell 1) := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have diff (p) (hp : p ∈ openCell 1) := (cp p (sub hp)).differentiableAt one_ne_zero
  rw [setIntegral_congr_set (seam_null cp),cell_change cart_preserves op.measurableSet diff inj] at zero
  rw [setIntegral_congr_set (cutBox_ae_openCell 1),← zero]
  apply setIntegral_congr_fun op.measurableSet
  intro p hp
  have e : u =ᶠ[𝓝 p] ψ ∘ P := by
    filter_upwards [op.mem_nhds hp] with q hq
    exact ((eq (mem_image_of_mem _ (sub hq))).trans (val q (sub hq))).symm
  dsimp only
  rw [e.fderiv_eq,fderiv_comp p (reg.differentiable one_ne_zero _) (diff p hp),
    ContinuousLinearMap.comp_apply,ref p (sub hp),map_smul,smul_eq_mul]

end Persist

end PlasmaLean.Circular.Construction.Flow
