/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortRotation

/-! # Angular and Lorentz costs of a momentum reading -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

namespace Detector
variable {B E : Set Space} {u : Jet Phase} {g : Phase → ℝ} {n j : ℕ}

variable {r : ℝ} {c : Space}

theorem drift (s : Phase) (p : 0 < r) (Y : SI.System W) (i : Fin 4) (c : Space) :
    (sensor Y i p c).2.1 s =
      fderiv ℝ (bump p c) s.2.2 ((Y.u i).A s.1 s.2.1 s.2.2) +
      Y.ν i ‖s.2.2‖ * Bath.AngleTest.lap (bump p c) s.2.2 := by
  simp [sensor,Kinetic.tensor,Tree.generator,Y.scattering]

theorem acceleration {B : ℝ} (s : Phase) (e : Y.E s.1 s.2.1 = 0)
    (h : ‖Y.B s.1 s.2.1‖ ≤ B) (i : Fin 4) :
    ‖(Y.u i).A s.1 s.2.1 s.2.2‖ ≤ |SI.light / Fusion.keV * SI.charge i| * (SI.light*B) := by
  rw [Y.acceleration,SI.force,e,zero_add,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_cross_le _ _).trans
    (mul_le_mul (SI.speed_le _ _) h (norm_nonneg _) light_pos.le)) (abs_nonneg _)

theorem drift_bound (p : 0 < r) (s : 4*r ≤ ‖c‖) (i : Fin 4) {B : ℝ} (m : 0 ≤ B) :
    ∃ H > (0:ℝ), ∀ (t : ℝ), 1 ≤ t → ∀ (W : Set Space) (Y : SI.System W)
      (z : Phase), Y.E z.1 z.2.1 = 0 → ‖Y.B z.1 z.2.1‖ ≤ B →
      Y.ν i ‖z.2.2‖ = t / ‖z.2.2‖^3 → |(sensor Y i p c).2.1 z| ≤ t * H := by
  obtain ⟨K,k⟩ := ((bump p c).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (((bump p c).contDiff (n:=1)).continuous_fderiv (by simp))
  obtain ⟨H,q,h⟩ := rotation_bound p s
  let J := |SI.light / Fusion.keV * SI.charge i| * (SI.light*B)
  have f : 0 ≤ K := (norm_nonneg _).trans (k 0)
  have a : 0 ≤ J := mul_nonneg (abs_nonneg _) (mul_nonneg light_pos.le m)
  refine ⟨K*J + H,by positivity,?_⟩
  intro t h₀ W Y z e b m
  rw [drift,m,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h _ (zero_le_one.trans h₀) _))
  rw [← Real.norm_eq_abs]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (k _) (acceleration z e b i) (norm_nonneg _) f)).trans ?_
  exact le_mul_of_one_le_left (mul_nonneg f a) h₀

end Detector
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
