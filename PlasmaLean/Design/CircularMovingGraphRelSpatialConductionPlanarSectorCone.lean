/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorWeights

/-! # Absolute current envelopes transferred to the two normal faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}


open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal
open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary
variable {ρ : ℝ} {A B J : Space → Space}
variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}


local instance : IsFiniteMeasure angles := by unfold angles; infer_instance

variable {K : ℝ} (p : SectorProfile ρ) (β : ℝ)

theorem face_envelope (f : PhysicalFace Ψ j) (ax : ∀ q, movedPoint Ψ j q ∈ domain)
    (bd : ∀ q ∈ angularBox, |normalFlux Ψ j q| ≤ K) (c : Continuous A)
    (trace : ∀ q, tubeField Ψ j A (0,q) =
      (p.angular β q.2 * normalFlux Ψ j q) • outward Ψ j q)
    (pc : 0 ≤ C)
    (b : ∀ q, LinearEnvelope T C (fun n => normalColumn (r n) R Ψ j q)) :
    LinearEnvelope T ((2*π)*K*C)
      (fun n t => faceTest Ψ j R (scale n) (blur (density (r n) t)) A) := by
  obtain ⟨m,v⟩ := normal_weight p β f ax bd
  simp_rw [normal_face_eq p β _ f c trace]
  have lim := LinearEnvelope.integral m pc
    (fun n => normalColumn_meas (r n) f R)
    (fun n q t => (Real.norm_eq_abs _).symm.trans_le (normalColumn_bound (r n) f R q t)) b
  exact lim.enlarge (mul_le_mul_of_nonneg_right v pc)

theorem NormalLimit.envelope {u : Realization T e M P D Z L d par angle H l r₀}
    {F : ℕ → ℝ → ℝ} (a : NormalLimit T R C F u)
    (fin : ∀ n, IntegrableOn (F n) (Ioc 0 T)) :
    LinearEnvelope T (2*currentCeiling e C L) F := by
  have b : CurrentBox (currentCeiling e C L) (normalCurrent u) := by
    have h := current_box u.solution.bounds.phase e L
    refine ⟨h.meas,fun z => (h.bound z).trans ?_⟩
    unfold currentCeiling
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a.cap (norm_nonneg _))
        measureReal_nonneg) (norm_nonneg _)
  refine linear_envelope fin (normal_signal_integrable u) ?_ a.limit
  intro t ht
  rw [← Real.norm_eq_abs,mul_assoc,mul_left_comm]
  exact normal_signal_bound u b ht.1

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
