/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFleetRateSet
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFleetFaces

/-! # Extending every measured solution with common tolerances -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched
namespace Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun Forms Contract Vacuum
open scoped Interval

open Gross.Tree.Kinetic
open Orbit.Magnetic

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : ℝ → Ray.MatrixField}
    {u : Traces v} {J : Gaps u} {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (chargeUnit ε) M 10} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)} {r : Measurement d}
    {K C₁ C E B Z R ρ H ζ l joules frac : ℝ} {X : InterfacePrice}

/-- No compactness or upper bound on the admissible set of angular
strengths enters this step. Existence is used from PerformanceOn. -/
theorem lift (site : Site v W ρ) (devices : ∀ w, ∀ᶠ Λ in atTop, Rapid.Devices b W H w Λ)
    (pH : 0 < H) (cover : Covers b y) (pe : 0 < ε) (ql : b.Q < L) (lf : L ≤ F)
    {rates : RateSet} (safe : ∀ α, rates α → ∀ i, 0 ≤ α i)
    (input : PerformanceOn b y W S L hi K C₁ C rates) :
    Combined b y W S L hi K C₁ C ρ H rates := by
  obtain ⟨g⟩ := radials b cover ql lf hi
  obtain ⟨_,_,_,_,_,p,_,z,_⟩ := b.compatible
  have pl : 0 ≤ L := p.le.trans (z.trans ql.le)
  unfold PerformanceOn at input
  unfold Combined
  filter_upwards [input,eventually_gt_atTop (0:ℝ)] with w h pw
  obtain ⟨E,B,Z,R,n⟩ := h
  obtain ⟨X,k⟩ := face_prices g pe pl pw
  refine ⟨E,B,Z,R,X,?_⟩
  intro ζ pz l l₀ joules pj frac pf
  filter_upwards [n,site.account g (devices w) pH k C₁ C pz l₀ pj pf] with Λ u t
  obtain ⟨a,z⟩ := u
  refine ⟨a,?_⟩
  intro α i
  obtain ⟨d,h,r,m,j,o⟩ := z α i
  exact ⟨d,h,r,t (safe α i) m j o⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
