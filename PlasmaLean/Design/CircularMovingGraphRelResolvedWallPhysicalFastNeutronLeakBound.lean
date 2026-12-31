/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronLeakShare
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronLeakEnergy

/-! # Release fraction measured against all-space fusion energy -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

open Charged
variable {r : Physical d L hi α K} {D : ℝ} {U : Set Space}

theorem lag_distance (d : 0 ≤ D)
    (k : ∀ x ∈ A, ∀ y ∈ A, dist (SI.light • x) (SI.light • y) ≤ D) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ (21.53/10^9 * D)/6.454 := by
  intro x i y j
  have z := k x i y j
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg Spatial.light_pos.le,
    ← dist_eq_norm,SI.light] at z
  refine (show dist x y ≤ 1/299792458 * D by linarith only [z]).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) d

def leak (r : Physical d L hi α K) (A : Set Space) (t : ℝ) : Prop :=
  let G := Stability.burn v.a.p b.P r.cells univ t
  0 < G ∧ 0.99 * G < exit r A (fun _ => 1) t ∧
  0.77 * (Q * G) < exit r A (Kernel.kineticTest Collision.N) t

theorem leak_of_readings (o : Charged.Readings r y (0.000001 * stock v W Λ))
    (m : MeasurableSet W) (l : volume (expand Λ W) ≠ ⊤)
    (n : ∀ i, 0 ≤ α i) (z : α 5 = 0) (w₀ : L ≤ F)
    (a : MeasurableSet A) (v₀ : volume A ≠ ⊤) (c : Convex ℝ A)
    (j : scaledOuter v.v Λ ⊆ A) (u : expand Λ W ⊆ A)
    (f : 0 < stock v W Λ) (p : t ∈ Ioc (0:ℝ) 10)
    (d₀ : 0 ≤ D) (k : ∀ x ∈ A, ∀ y ∈ A, dist (SI.light • x) (SI.light • y) ≤ D)
    (g : short v W Λ (21.53/10^9 * D) t) :
    leak r A t := by
  let δ := 21.53/10^9 * D
  have e : 0 ≤ δ := by unfold δ; positivity
  have h : t-δ ∈ Icc (0:ℝ) 10 :=
    ⟨sub_nonneg.mpr (g.lag p.1 f).le,(sub_le_self _ e).trans p.2⟩
  obtain ⟨h₁,h₂⟩ := share o m l a j u f p e g
  have q := Ioc_subset_Icc_self p
  have a₀ : 0 ≤ δ/6.454 := div_nonneg e (by norm_num)
  have b₁ := (event_release r n z w₀ q a v₀ c a₀ (lag_distance d₀ k)).1.1
  have b₂ := (energy_release r n z w₀ q a v₀ c a₀ (lag_distance d₀ k)).1.1
  rw [show 6.454*(δ/6.454) = δ by ring] at b₁ b₂
  have i : 0 < Stability.burn v.a.p b.P r.cells univ t :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) f) p.1) h₁
  have j₁ : Stability.burn v.a.p b.P r.cells A (t-δ) ≤ exit r A (fun _ => 1) t := by
    rw [Stability.burn,intervalIntegral.integral_of_le h.1]
    exact b₁
  refine ⟨i,h₂.trans_le j₁,?_⟩
  refine lt_of_lt_of_le ?_ ((energy_floor r A h).trans b₂)
  have m := mul_lt_mul_of_pos_left h₂ (show 0 < Q-3900 by linarith only [Q_bounds.1])
  linarith only [m,mul_lt_mul_of_pos_right Q_bounds.1 i,i]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
