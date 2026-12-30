/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformScan
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxLifetime
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxTailField
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPrior

/-! # Common kinetic field bounds before choosing the scattering strengths -/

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
variable {τ β c e T P₀ R N Q L F S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {hi : Rel.Collision.A+7000 ≤ F} {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℕ → ℝ} {pw : ∀ n, 0 < w n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}

open SheetRun Pulse.Retarded Pulse.Retarded.Tail
variable {A : ℝ}

abbrev RateSet := (Fin 6 → ℝ) → Prop

theorem cube_meas (α : Fin 6 → ℝ) (i : Fin 6) :
    Measurable (fun s : ℝ => α i / s^3) := by fun_prop

/-- A large bound for the entire stopped history and a smaller one
on any early interval with a sufficiently small tail. The angular
regularization threshold may depend on the selected rates. -/
def Common (v : Device τ β) (e T : ℝ) (p : 0 ≤ T) (P : Parameters)
    (P₀ R N Q L : ℝ) (s : Sensors) (rates : RateSet) (C₀ X : ℝ)
    (cut : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∃ B σ η : ℝ, 0 < σ ∧ 0 < η ∧ ∀ᶠ Λ : ℝ in atTop,
    ∀ α, rates α → ∀ {w : ℝ} {pw : 0 < w} {pl : 0 < Λ}
      {f₀ : Total} {δ ε : ℝ} {k : MaxwellGroup.Kernel},
    k.UnitAt ε → 0 < δ → δ ≤ cut α →
    ∀ r : Run v pw pl e T p P P₀ R N Q L s f₀ k (cube_meas α) δ,
      σ ≤ r.time ∧
      (∀ t ∈ Icc 0 r.time, size k r.pos.le (prefixHistory r.le r.u) C₀ t ≤ B) ∧
      ∀ a : ℝ, 0 < a → a ≤ r.time →
        (∀ x : Space, ∀ᵐ t ∂volume.restrict (Icc 0 a), scan Q r.f (doubled k x) t ≤ η) →
        ∀ t ∈ Icc 0 a, size k r.pos.le (prefixHistory r.le r.u) C₀ t ≤ X

def UniformBudget (v : Device τ β) (e T : ℝ) (p : 0 ≤ T) (P : Parameters)
    (P₀ R N Q : ℝ) (d : 0 ≤ P.A+T*N) (rates : RateSet) (C₀ : ℝ) : Prop :=
  ∃ X ≥ 0, ∀ L > Q, ∀ F : ℝ, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ cut, (∀ α, rates α → 0 < cut α) ∧
      Common v e T p P P₀ R N Q L (Sensors.radial _ d F hi) rates C₀ X cut

theorem common_box (bd : LaunchCap.Bounds v.v v.H C₀)
    (pt : 0 < T) (pq : 1 ≤ Q) (hq : P₀ ≤ Q)
    (U : ℝ) (d : 0 ≤ P.A+T*N) (e R : ℝ) :
    UniformBudget v e T pt.le P P₀ R N Q d (fun α => ∀ i, α i ∈ Icc (0:ℝ) U) C₀ := by
  obtain ⟨B,_,free⟩ := uniform_free v pt
  obtain ⟨X,pX,estimate⟩ := Tail.field_box masses_pos (charges e) U pq (stopBudget P T N)
    C₀ T (P.loss+shift P) B
  refine ⟨X,pX,?_⟩
  intro L ql F hi
  obtain ⟨J,t₀,_,p₀,_,life⟩ := lifetime_box bd pt ql U P N e
  let s := Sensors.radial _ d F hi
  let G := combined P (s.theta v.a.p) (s.gain v.a.p P)
  obtain ⟨η,pη,v₀⟩ := estimate L ql.le G J
  refine ⟨fun _ => 1,fun _ _ => zero_lt_one,J,t₀,η,p₀,pη,?_⟩
  filter_upwards [free,life] with Λ init data
  intro α ha w pw pl f₀ δ ε k unit pd _ r
  have l := data ha rfl (cube_meas α) unit pd r
  refine ⟨l.1,l.2,?_⟩
  have cost : Tail.Budget r.pulse (stopBudget P T N) C₀ Q L T J := by
    refine ⟨r.caps bd ql.le unit pd,le_rfl,?_,l.2⟩
    filter_upwards [r.prepared.1.momentum] with z hz q
    exact hz fun h => q (closedBall_subset_closedBall hq h)
  intro a pa le
  exact v₀ ha rfl (cube_meas α) cost r.prepared.2.2 unit
    (fun y hy => init pw pl _ _ unit y (Icc_subset_Icc_right r.le hy)) pa le

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
