/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteSmooth
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteObserved
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltBudget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltSupply

/-! # A fixed-scale budget for arbitrary nonnegative scattering amplitudes -/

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

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β T P₀ N Q C₀ Λ w : ℝ} {P : Parameters} {v : Device τ β}

open SheetRun Pulse.Retarded Pulse.Retarded.Tail

/-- For a fixed physical smoothing width one tail price and one family
of angular refinements suffice simultaneously at every positive dilation. -/
theorem fixed_uniform (bd : LaunchCap.Bounds v.v v.H C₀)
    (pw : 0 < w) (pt : 0 < T) (pq : 1 ≤ Q) (hq : P₀ ≤ Q)
    (d : 0 ≤ P.A+T*N) (e R : ℝ) :
    ∃ X ≥ 0, ∀ L > Q+2, ∀ F : ℝ, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ cut : (Fin 6 → ℝ) → ℝ, (∀ α, (∀ i, 0 ≤ α i) → 0 < cut α) ∧
        ∀ {Λ : ℝ} (pl : 0 < Λ), FixedCommon v pw pl e T pt.le P P₀ R N Q L
          (Sensors.radial _ d F hi) (fun α => ∀ i, 0 ≤ α i) C₀ X cut := by
  let B := FixedWave.price C₀ T pw
  have pq₂ : 1 ≤ Q+2 := by linarith
  have hq₂ : P₀ ≤ Q+2 := by linarith
  obtain ⟨X,pX,estimate⟩ := Tail.field_all Tilt.supplies masses_pos (charges e) pq₂
    (stopBudget P T N) C₀ T (P.loss+shift P) B
  refine ⟨X,pX,?_⟩
  intro L ql₂ F hi
  have ql : Q < L := by linarith
  obtain ⟨J,pJ,initial⟩ := Pulse.Retarded.field_all Tilt.supplies masses_pos (charges e) L
    (stopBudget P T N) C₀ T (P.loss+shift P) B
  let s := Sensors.radial _ d F hi
  let G := combined P (s.theta v.a.p) (s.gain v.a.p P)
  obtain ⟨η,pη,v₀⟩ := estimate L ql₂.le G J
  choose! r₀ pr₀ a using fun (α : Fin 6 → ℝ) (ha : ∀ i, 0 ≤ α i) => initial ha
  choose! r₁ pr₁ b using fun (α : Fin 6 → ℝ) (ha : ∀ i, 0 ≤ α i) => v₀ ha
  refine ⟨fun α => min (r₀ α) (r₁ α),fun α ha => lt_min (pr₀ α ha) (pr₁ α ha),?_⟩
  intro Λ pl
  have init := fixed_free bd pw pl pt.le
  refine ⟨J,
    min T ((L-Q)/(1+‖charges e‖*J)),η,
    lt_min pt (div_pos (sub_pos.mpr ql) (by positivity)),pη,?_⟩
  intro α ha f₀ δ ε k unit pd fine r
  have l := a α ha rfl (cube_meas α) (le_min_iff.mp fine).1 (r.caps bd ql.le unit pd)
    r.prepared.2.2 unit (fun t ht => init _ _ unit t (Icc_subset_Icc_right r.le ht))
  refine ⟨stop_lower r.stop l,l,?_⟩
  have cost : Tail.Budget r.pulse (stopBudget P T N) C₀ (Q+2) L T J := by
    refine ⟨r.caps bd ql.le unit pd,by linarith,?_,l⟩
    filter_upwards [r.prepared.1.momentum] with z hz q
    exact hz fun h => q (closedBall_subset_closedBall hq₂ h)
  intro t pn le
  exact b α ha rfl (cube_meas α) (le_min_iff.mp fine).2 cost r.prepared.2.2 unit
    (fun y hy => init _ _ unit y (Icc_subset_Icc_right r.le hy)) pn le

/-- The conditional tail bound precedes the choice of momentum aperture.
Only the angular approximation requires a threshold depending on the rates. -/
theorem fixed_all (bd : LaunchCap.Bounds v.v v.H C₀)
    (pw : 0 < w) (pl : 0 < Λ) (pt : 0 < T) (pq : 1 ≤ Q) (hq : P₀ ≤ Q)
    (d : 0 ≤ P.A+T*N) (e R : ℝ) :
    FixedBudget v pw pl e T pt.le P P₀ R N Q d (fun α => ∀ i, 0 ≤ α i) C₀ := by
  obtain ⟨X,hX,H⟩ := fixed_uniform bd pw pt pq hq d e R
  refine ⟨X,hX,?_⟩
  intro L ql F hi
  obtain ⟨cut,pc,j⟩ := H L ql F hi
  exact ⟨cut,pc,j pl⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
