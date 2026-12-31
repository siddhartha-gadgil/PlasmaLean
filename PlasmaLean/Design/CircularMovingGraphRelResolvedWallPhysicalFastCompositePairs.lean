/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositePaired

/-! # Uniform rate of the four-state comparison -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged

theorem Controlled.pairs (f : Controlled d L hi)
    (h : Chamber d L hi) (y : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10, ∃ X U A Z : Total,
        Comparison r Y t η B X U A Z ∧ (η ≤ t → Along X U (η * B)) := by
  obtain ⟨H,p,B,k,g⟩ := f.strong_rate h y
  obtain ⟨T,tw,C,c,a⟩ := h.opening
  obtain ⟨D,d',u⟩ := h.initial_price y
  let E := size (envelope x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))))
  have ep : 0 ≤ E := size_nonneg _
  have pt := tw.1
  let B₀ := max (max C D) (max B E)
  have m : 0 < B₀ := by unfold B₀; positivity
  refine ⟨max H (b.Rₘ^3) / T^2,by positivity,B₀,m,?_⟩
  intro η v α n l K r t ht
  let s := T*η
  have sp : 0 < s := mul_pos pt v.1
  have sl : s ≤ η := mul_le_of_le_one_left v.1.le tw.2
  have st : s ≤ T := mul_le_of_le_one_right pt.le v.2
  obtain ⟨X,i,rX⟩ := population_actual r n ht
  obtain ⟨U,j,rU⟩ := population_radial h y ht
  obtain ⟨A,w,rA⟩ := population_spin h n ht.1
  obtain ⟨Z,z,rZ⟩ := population_radial h y (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 10))
  have zz := z.trans y.initial
  refine ⟨X,U,A,Z,?_⟩
  rcases lt_or_ge t s with b₀|b₀
  · have b₁ := b₀.trans_le sl
    obtain ⟨F,j',q⟩ := a α n r t ⟨ht.1,b₀.le.trans st⟩
    refine ⟨⟨i,j,w,zz,rX,rU,rA,rZ,Or.inl ⟨b₁.le,?_,?_⟩⟩,fun v => (b₁.not_ge v).elim⟩
    · rw [min_eq_left b₁.le]
      exact Along.actual (bound (q.mono (mul_le_mul_of_nonneg_left
        ((le_max_left ..).trans (le_max_left ..)) ht.1))) j' i w
    rw [min_eq_left b₁.le]
    exact Along.regular (bound ((u t ht).mono (mul_le_mul_of_nonneg_left
      ((le_max_right ..).trans (le_max_left ..)) ht.1))) j zz
  have y₁ (i : Fin 6) (j : i ≠ 5) : max H (b.Rₘ^3) / s^2 ≤ α i :=
    (show max H (b.Rₘ^3) / s^2 = max H (b.Rₘ^3) / T^2 / η^2 by
      unfold s; rw [mul_pow]; ring).trans_le (l i j)
  obtain ⟨F,o,j'⟩ := g s ⟨sp,sl.trans v.2⟩ α n
    (fun i k => (div_le_div_of_nonneg_right (le_max_left ..)
      (sq_nonneg s)).trans (y₁ i k)) r t ⟨b₀,ht.2⟩
  have w₀ := spin_damped d sp n (fun i k => (div_le_div_of_nonneg_right (le_max_right ..)
    (sq_nonneg s)).trans (y₁ i k)) b₀
  have w₁ : Along X U (min t η * B₀) := Along.actual
    (o.mono (mul_le_mul (le_min b₀ sl) ((le_max_left ..).trans (le_max_right ..))
      k.le (sp.le.trans (le_min b₀ sl)))) j' i j
  have w₂ : Along A Z (min t η * B₀) := Along.regular
    (w₀.mono (mul_le_mul (le_min b₀ sl) ((le_max_right ..).trans (le_max_right ..))
      ep (sp.le.trans (le_min b₀ sl)))) w zz
  exact ⟨⟨i,j,w,zz,rX,rU,rA,rZ,Or.inr ⟨w₁,w₂⟩⟩,fun x => min_eq_right x ▸ w₁⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
