/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSizeCone

/-! # A shape-independent lower bound for protected regions with a gross cap -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open CrossingSize
namespace Measurement
variable (r : Measurement d)

variable (h : d.Preserved y r.cells)
include h

/-- For this isotropic model, any ball containing the measuring surface
has a lower radius set by the crossing budget. No star-shape hypothesis
is needed on the enclosed domain or its chart. -/
theorem radius_floor (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    (ma : MeasurableSet A) (j : A ⊆ protectedSI v W w Λ) (p : r.ElectronCap X A frac)
    (a : 0 < volume.real A) (k : Bornology.IsBounded A) (m : frontier A ⊆ X '' angularCell)
    (u : range X ⊆ closedBall U ρ) :
    1070259075.06 ≤ frac * ρ := by
  have l : 0 ≤ ρ := (dist_nonneg (x:=X 0) (y:=U)).trans (mem_closedBall.mp (u (mem_range_self 0)))
  have w := mul_le_mul_of_nonneg_left (r.volume_floor h f c ma j p) l
  have t := mul_le_mul_of_nonneg_left (volume_radius k m c l u)
    (by norm_num : (0:ℝ) ≤ 356753025.02)
  apply (mul_le_mul_iff_of_pos_right a).mp
  linarith only [w,t]

theorem scaled_floor (c : ContDiff ℝ 2 X) (ma : MeasurableSet A)
    (j : expand Λ A ⊆ shieldInner v W w Λ) (k : Bornology.IsBounded A)
    (m : frontier A ⊆ X '' angularCell) (t : r.Crossings X A frac joules)
    (u : range ((SI.light*Λ) • X) ⊆ closedBall U ρ) :
    1070259075.06 ≤ frac * ρ := by
  let D := SI.light*Λ
  have g : 0 < D := mul_pos light_pos d.length
  have s : ContDiff ℝ 2 (D • X) := contDiff_const.smul c
  have a : MeasurableSet (Gross.region A D) :=
    (Homeomorph.smulOfNeZero D g.ne').measurableEmbedding.measurableSet_image' ma
  have i := physical_region d.length j
  have b := t.limited.stock .electron
  rw [r.stock h a i,launchShare,mul_one] at b
  have l : 0 < volume.real (Gross.region A D) := pos_of_mul_pos_left b (by positivity)
  refine r.radius_floor h t.face s a i (r.cap_of_limited h t.face s t.limited) l (k.smul₀ D) ?_ u
  change frontier ((Homeomorph.smulOfNeZero D g.ne') '' A) ⊆ (D • X) '' angularCell
  rw [← Homeomorph.image_frontier]
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨z,hz,rfl⟩ := m hq
  exact ⟨z,hz,rfl⟩

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
