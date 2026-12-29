/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxCell

/-! # Uniform recovery of the full velocity moment on the collar -/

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


open CollarEnergy

variable {r} {V₀ E₀ η : ℝ} {w : Window}

theorem Budget.loss (j : Budget r V₀ E₀) (c : Covers w (masses i) η) (p : 0 < η)
    (q : Probe a B) (pb : 0 ≤ B) (sub : tsupport a ⊆ collar d.v Λ 23)
    (ht : t ∈ Icc (0:ℝ) 10) (E : Space) :
    |moment i a (velocity (masses i) E) r.cells t -
      moment i a (w.component 0 (masses i) E) r.cells t| ≤
      η * (B * ‖E‖ * E₀) * Λ^2 := by
  have u := collar_compact d.v j.size 23
  have k : HasCompactSupport a := u.of_isClosed_subset (isClosed_tsupport _) sub
  have b (z : Space) := cell_loss r c p E z t
  let f (z : Space) := a z * sample i (velocity (masses i) E) (r.cells t z) -
    a z * sample i (w.component 0 (masses i) E) (r.cells t z)
  have out (z : Space) (l : z ∉ collar d.v Λ 23) : f z = 0 := by
    unfold f
    rw [image_eq_zero_of_notMem_tsupport (mt (@sub z) l),zero_mul,zero_mul,sub_self]
  unfold moment
  rw [← integral_sub (velocity_integrable r q k i E t) (product_finite r w 0 E q k i t),
    ← Real.norm_eq_abs,support_integral u.measurableSet out]
  have l : IntegrableOn (cost r t) (collar d.v Λ 23) :=
    ((ledger r j.pos).energy t).integrableOn
  refine (norm_integral_le_of_norm_le (l.const_mul (B*(η*‖E‖))) ?_).trans ?_
  · filter_upwards with z
    change ‖f z‖ ≤ B * (η * ‖E‖) * cost r t z
    unfold f
    rw [← mul_sub,norm_mul,Real.norm_eq_abs (_ - _),mul_assoc B]
    exact mul_le_mul (q.value z) (b z) (abs_nonneg _) pb
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (j.energy t ht) (by positivity)).trans_eq (by ring)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
