/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryConversion

/-! # The early heat bill is quadratic in time -/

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


namespace Inventory

variable {A : Set Space} {R K t : ℝ}

theorem Probe.instant (o : Probe A (heat R)) (l : L ≤ R) (m : volume A ≠ ⊤)
    (r : Physical d L hi α K) {F : Species.Phase → ℝ}
    (p : Bound (F - spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t) η)
    (u : ∀ᵐ z, ∀ᵐ p ∂Species.μ, F (z,p) = r.cells t z p) :
    alphaRate v.a.p r.cells A t ≤ 3 * (‖o.op‖*η) := by
  let D := F - spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t
  have fi : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact m.lt_top⟩
  have j : IntegrableOn (Charged.moment D (heat R)) A :=
    ((Charged.moment_bound p (heat_mem R)).1.restrict A).integrable (by norm_num)
  have e := Charged.meter_space r (Operation.deposit_meter v.a.p b.box) t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (o.estimate p)) (by norm_num : (0:ℝ) ≤ 3))
  rw [← integral_const_mul]
  refine integral_mono_ae e.integrableOn (j.const_mul 3) ?_
  filter_upwards [ae_restrict_of_ae u] with z g
  refine (deposited_le v.a.p (r.packed_cells.packed t z) l).trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [g] with p h₀
  rcases p with ⟨i,y⟩
  by_cases q : i = 4
  · subst i
    rw [Pi.sub_apply,h₀,spin_absent,sub_zero]
  simp [heat,test,indicator,q]

theorem Probe.early (o : Probe A (heat R)) (l : L ≤ R) (m : volume A ≠ ⊤)
    (h : Chamber d L hi) (e : 0 < η) :
    ∃ T ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 T,
        alphaEnergy v.a.p r.cells A t ≤ η*t := by
  obtain ⟨T,a,C,k,u⟩ := opening_law d h.room.le hi
  have q : 0 < 3*‖o.op‖*C+1 := by positivity
  refine ⟨min T (η/(3*‖o.op‖*C+1)),⟨lt_min a.1 (div_pos e q),
    (min_le_left ..).trans a.2⟩,?_⟩
  intro α p K r t ht
  have b := Charged.meter_interval r (Operation.deposit_meter v.a.p b.box)
    (t:=t) ⟨ht.1,ht.2.trans ((min_le_left ..).trans (a.2.trans (by norm_num)))⟩ A
  rw [alphaEnergy,show η*t = ∫ _x in (0:ℝ)..t, η by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] ]
  refine intervalIntegral.integral_mono_on ht.1 b intervalIntegrable_const ?_
  intro s hs
  obtain ⟨f,g,i⟩ := u α p r s ⟨hs.1,hs.2.trans (ht.2.trans (min_le_left ..))⟩
  refine (o.instant l m r i g).trans ?_
  have v := (le_div_iff₀ q).mp (hs.2.trans (ht.2.trans (min_le_right ..)))
  linarith only [v,hs.1]

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
