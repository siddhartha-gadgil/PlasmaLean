/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeShift
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastModulus

/-! # Composite charged approximation including the complete opening layer -/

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

theorem Controlled.power (f : Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) (m : Modulus d L hi 0) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc η (10:ℝ),
      ∃ F : Species.Phase → ℝ,
      Bound ((Mild.marked slots).indicator (F - ⇑(Y t))) (η*B) ∧
      ∀ᵐ x, ∀ᵐ z ∂Species.μ, F (x,z) = r.cells t x z := by
  simpa only [zero_add,mul_one,pow_one] using f.modulus h y m

theorem Controlled.composite_of_modulus (f : Controlled d L hi)
    (h : Chamber d L hi) (y : Isotropic d L hi Y) (m : Modulus d L hi 0) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10, ∃ F : Species.Phase → ℝ,
        Bound ((Mild.marked slots).indicator
          ((F - ⇑(Y t)) - (spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t -
            radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ)))))) (min t η * B) ∧
        ∀ᵐ x, ∀ᵐ z ∂Species.μ, F (x,z) = r.cells t x z := by
  obtain ⟨H,p,B,k,g⟩ := f.power h y m
  obtain ⟨T,tw,C,c,a⟩ := h.opening
  obtain ⟨D,d',u⟩ := h.initial_price y

  let E := size (envelope x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))))
  have ep : 0 ≤ E := size_nonneg _
  have pt := tw.1
  refine ⟨max H (b.Rₘ^3) / T^2,by positivity,max (C+D) (B+E),by positivity,?_⟩
  intro η v α n l K r t ht
  let s := T*η
  have sp : 0 < s := mul_pos pt v.1
  have sl : s ≤ η := mul_le_of_le_one_left v.1.le tw.2
  have st : s ≤ T := mul_le_of_le_one_right pt.le v.2
  rcases le_total t s with b₀|b₀
  · obtain ⟨F,j,q⟩ := a α n r t ⟨ht.1,b₀.trans st⟩
    have i := q.sub (u t ht)
    rw [show ∀ a b c d : Species.Phase → ℝ, a - b - (c - d) = a - c - (b - d) from
      fun _ _ _ _ => by abel,← mul_add] at i
    rw [min_eq_left (b₀.trans sl)]
    exact ⟨F,bound (i.mono (mul_le_mul_of_nonneg_left (le_max_left ..) ht.1)),j⟩
  have y₁ (i : Fin 6) (j : i ≠ 5) : max H (b.Rₘ^3) / s^2 ≤ α i :=
    (show max H (b.Rₘ^3) / s^2 = max H (b.Rₘ^3) / T^2 / η^2 by
      unfold s; rw [mul_pow]; ring).trans_le (l i j)

  obtain ⟨F,o,j⟩ := g s ⟨sp,sl.trans v.2⟩ α n
    (fun i k => (div_le_div_of_nonneg_right (le_max_left ..)
      (sq_nonneg s)).trans (y₁ i k)) r t ⟨b₀,ht.2⟩
  have z := spin_damped d sp n (fun i k => (div_le_div_of_nonneg_right (le_max_right ..)
    (sq_nonneg s)).trans (y₁ i k)) b₀
  have e := o.sub z
  rw [← cut_sub,← mul_add] at e
  exact ⟨F,e.mono (mul_le_mul (le_min b₀ sl) (le_max_right ..)
    (add_nonneg k.le ep) (sp.le.trans (le_min b₀ sl))),j⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
