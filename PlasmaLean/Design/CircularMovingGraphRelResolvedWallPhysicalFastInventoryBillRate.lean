/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryRetained

/-! # An inverse-square rate for every prefix of a regional energy budget -/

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

variable {A : Set Space}

/-- The regional debt above actual birth energy can be made at most ηt
for every prefix with a single threshold H/η² for the five charged
species. No condition on neutron scattering beyond nonnegativity. -/
theorem birth_budget_rate (m : MeasurableSet A) (a : volume A ≠ ⊤)
    (c : Charged.Controlled d L hi) (h : Chamber d L hi) (f : L ≤ F) :
    ∃ H > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
        alphaEnergy v.a.p r.cells A t ≤ (∫ u in (0:ℝ)..t, birth r A u) + η*t := by
  obtain ⟨Y,y⟩ := h.limit
  obtain ⟨R,n⟩ := reaches b.P L
  obtain ⟨o⟩ := probe m a (heat_mem R)
  obtain ⟨T,u,B,p,j⟩ := o.start a h n.1
  obtain ⟨V,w,H,l,C,q,g⟩ := o.power_rate a n c h f y
  let D := 2636.4 * volume.real A
  have d₀ : 0 ≤ D := mul_nonneg (by norm_num) measureReal_nonneg
  let J₀ := B+3*D+C
  have r₀ : 0 < J₀+1 := by unfold J₀; positivity
  let Z := min T (1/(J₀+1))
  have z : 0 < Z := lt_min u.1 (div_pos one_pos r₀)
  have z₁ : J₀*Z ≤ 1 := by
    have j₁ := (le_div_iff₀ r₀).mp (show Z ≤ 1/(J₀+1) from min_le_right ..)
    linarith only [z,j₁]
  refine ⟨H/Z^2,by positivity,?_⟩
  intro η e α k i K r t ht
  have eu : Z*η ≤ T := (mul_le_of_le_one_right z.le e.2).trans (min_le_left ..)
  have ev := mul_pos z e.1
  have x₀ := g (Z*η) ⟨ev,eu.trans u.2⟩ α k (fun n l => by
    rw [show H / (Z*η)^2 = H / Z^2 / η^2 by ring]
    exact i n l) r
  refine (w.integrated r p d₀ q ⟨ev.le,eu⟩ (j α k r) x₀ ht).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by rw [← mul_assoc]; exact mul_le_of_le_one_left e.1.le z₁) ht.1)

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
