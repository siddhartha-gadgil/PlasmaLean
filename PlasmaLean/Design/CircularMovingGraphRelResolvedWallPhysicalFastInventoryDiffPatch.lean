/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffZone
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnGain

/-! # A nonempty burning patch suffices for a positive trace -/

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
open scoped Pointwise
open WallDiffusion

variable {A D : Set Space} {i : Fin 4} {t K : ℝ}

theorem on_patch {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {U V : Set X} (m : μ U ≠ 0) (sub : U ⊆ V) (u : IntegrableOn f V μ)
    (n : ∀ᵐ x ∂μ.restrict V, 0 ≤ f x) (p : ∀ᵐ x ∂μ.restrict U, 0 < f x) :
    0 < ∫ x in V, f x ∂μ := by
  by_contra! q
  have e := (integral_eq_zero_iff_of_nonneg_ae n u).mp (le_antisymm q (integral_nonneg_of_ae n))
  have a : ∀ᵐ _ ∂μ.restrict U, False := by
    filter_upwards [ae_mono (Measure.restrict_mono sub (le_refl μ)) e,p] with z eq h
    exact h.ne' eq
  simp [ae_iff,m] at a

theorem fiber_nonneg (h : Chamber d L hi) (g : Isotropic d L hi Y)
    (ht : t ∈ Icc (0:ℝ) 10) (i : Fin 4) :
    ∀ᵐ z : Space, 0 ≤ ∫ p : Space, Y t (z,i.castSucc.castSucc,p) * diffusivity i p := by
  filter_upwards [Measure.ae_ae_of_ae_prod (h.bounds g ht)] with z a
  apply integral_nonneg_of_ae
  filter_upwards [species_ae a i.castSucc.castSucc] with p e
  exact mul_nonneg e.1.1 (diffusivity_nonneg i p)

/-- Any positive-volume patch of either homogeneous cell gives a positive coefficient
for all four thermal species. The argument uses the time interval after one second. -/
theorem patch {n : ℝ} {z : Zone v.a c n} {R a : ℝ}
    (h : Chamber d L hi) (g : Isotropic d L hi Y) (o : Cuts.Regular D)
    (cfg : Settings (gate b hi) b.P a R L c) (cov : (inventory z).Cover a R)
    (m : MeasurableSet A) (p : volume A ≠ 0) (j : A ⊆ window D)
    (seed : ∀ u ∈ A, ∀ p, radialSeed x (Spatial.chargeUnit ε)
      (J.state w Λ (S (w / Λ))) (u,p) = value (inventory z).profile 0 p)
    (i : Fin 4) : 0 < diffusion D Y i := by
  have l := h.localize g (cfg.ref cov le_rfl) m (ae_of_all _ fun _ k => seed _ k _)
  have fi : IsFiniteMeasure (volume.restrict (window D)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (window_finite o).lt_top⟩
  have light := light_pos
  have f := (predicted_time o h g i).const_mul ((10:ℝ)^20 * SI.light^3)
  refine on_patch (U:=Icc (1:ℝ) 10) (by norm_num [Real.volume_Icc])
    (Icc_subset_Ioc zero_lt_one le_rfl) (f.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (by positivity)
      (integral_nonneg_of_ae (ae_restrict_of_ae (fiber_nonneg h g (Ioc_subset_Icc_self ht) i)))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have e : t ∈ Icc (0:ℝ) 10 := ⟨zero_le_one.trans ht.1,ht.2⟩
  refine mul_pos (by positivity) (on_patch p j
    (((predicted_space h g e i).restrict (window D)).integrable (by norm_num))
    (ae_restrict_of_ae (fiber_nonneg h g e i)) ?_)
  filter_upwards [ae_restrict_mem m,ae_restrict_of_ae
    (Measure.ae_ae_of_ae_prod (l t e))] with u a k
  apply lt_of_lt_of_eq (zone_pos z i ht)
  apply integral_congr_ae
  filter_upwards [species_ae k i.castSucc.castSucc] with p w
  exact congrArg (fun v => v * diffusivity i p) (w a).symm

end Inventory

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
