/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryStorage

/-! # Power comparisons at the end of a shrinking startup interval -/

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

/-- After a startup interval of length η, the measured production minus
deposition tracks the limiting storage derivative at order η. -/
theorem Probe.power_rate (o : Probe A (heat R)) (m : volume A ≠ ⊤) (n : Reaches b.P L R)
    (c : Charged.Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ V : ℝ → ℝ, Store (fun t => o.op (Y t)) V (2636.4 * volume.real A) ∧
    ∃ H > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
    (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η ^ 2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Ioo η 10, |power r A t - V t| ≤ C*η := by
  obtain ⟨V,j,k⟩ := reaction_derivative h f y
  obtain ⟨H,a,C,q,_,_,u⟩ := c.spectra h f y
  refine ⟨fun t => o.op (V t),o.store m n h y j k,H,a,‖o.op‖ * C,by positivity,?_⟩
  intro η e α w p K r t ht
  have v : t ∈ Ioo (0:ℝ) 10 := ⟨e.1.trans ht.1,ht.2⟩
  obtain ⟨U,_,_,z,_,_,g,_⟩ := u η e α w p r t (Ioo_subset_Icc_self v)
  obtain ⟨D,b₀,i⟩ := g.2 ht.1.le
  obtain ⟨X,x₀,d₁⟩ := (k t v).2
  have a : X = U := Lp.ext (x₀.trans z.symm)
  subst X
  refine (o.balance n r m b₀ ?_).trans_eq (by ring)
  filter_upwards [i,d₁] with z z₁ z₂
  filter_upwards [z₁,z₂.2] with u w₁ w₂
  rw [w₁,w₂,sub_sub_cancel]

/-- A linear-in-time power bound at startup, uniform even in the rates. -/
theorem Probe.start (o : Probe A (heat R)) (m : volume A ≠ ⊤)
    (h : Chamber d L hi) (l : L ≤ R) :
    ∃ T ∈ Ioc (0:ℝ) 1, ∃ B ≥ (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 T,
        alphaEnergy v.a.p r.cells A t ≤ B*t*t := by
  obtain ⟨T,a,C,k,u⟩ := opening_law d h.room.le hi
  let B := 3 * (‖o.op‖ * C)
  refine ⟨T,a,B,by unfold B; positivity,?_⟩
  intro α p K r t ht
  have b := Charged.meter_interval r (Operation.deposit_meter v.a.p b.box)
    (t:=t) ⟨ht.1,ht.2.trans (a.2.trans (by norm_num))⟩ A
  rw [alphaEnergy,show B*t*t = ∫ _ in (0:ℝ)..t, B*t by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] ]
  refine intervalIntegral.integral_mono_on ht.1 b intervalIntegrable_const ?_
  intro s hs
  obtain ⟨f,g,i⟩ := u α p r s ⟨hs.1,hs.2.trans ht.2⟩
  refine (o.instant l m r i g).trans ?_
  have j : 0 ≤ B := by unfold B; positivity
  exact le_trans (le_of_eq (by unfold B; ring)) (mul_le_mul_of_nonneg_left hs.2 j)

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
