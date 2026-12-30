/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWidth
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformFull

/-! # One choice of both length scales before the six rates -/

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

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}
variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
    {h : ∀ i, Measurable (rate i)}
variable {S : Space → Space →ₗ[ℝ] Space}
   {u : Mollifier.Traces v} {J : Mollifier.Gaps u} {Rₘ C K D : ℝ}

open Mollifier

variable (b : Family J x e K₀ T)
    {hi : Rel.Collision.A+7000 ≤ F}

theorem Family.uniform_span (pt : 0 < T) (ql : b.Q < L)
    {X : ℝ} (px : 0 ≤ X) (slack : b.Q + T*(‖charges e‖ * X) < L)
    (bd : LaunchCap.Bounds v.v v.H C₀) (pq : 1 ≤ b.Q)
    {rates : RateSet} {cut : (Fin 6 → ℝ) → ℝ}
    (p : Common v e T pt.le b.P b.P₀ b.R b.N b.Q L (Sensors.radial _ b.box F hi) rates C₀ X cut)
    (cells : b.Limits L F hi)
    {ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    (unit : ∀ n, (k n).UnitAt (ε n)) (pos : ∀ n, 0 < ε n)
    (lim : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ w in atTop, ∀ᶠ Λ in atTop, ∀ᶠ n in atTop,
      ∀ pw : 0 < w, ∀ pl : 0 < Λ, ∀ S, Correction J (w/Λ) K₀ S →
      ∀ a : Profile J x e w Λ b.Rₘ b.C b.K b.D S,
      ∀ α, rates α → ε n ≤ cut α →
      ∀ r : Run v pw pl e T pt.le b.P b.P₀ b.R b.N b.Q L (Sensors.radial _ b.box F hi)
        a.data.total (k n) (cube_meas α) (ε n), r.time = T := by
  apply diagonal
  intro w Λ m _ _ large broad thin advance
  by_contra! bad
  obtain ⟨φ,mono,short⟩ := extraction_of_frequently_atTop bad
  choose pw pl S corr a α ha low r fail using short
  have t := mono.tendsto_atTop
  have adv := advance.comp t
  have c := cells pw pl (large.comp t) (broad.comp t) (thin.comp t) corr a
  have full := p.full (k:=k ∘ m ∘ φ) (ε:=ε ∘ m ∘ φ) (δ:=ε ∘ m ∘ φ)
    (f₀:=fun j => (a j).data.total) (pw:=pw) (pΛ:=pl)
    px slack u bd ql pq ha low r (large.comp t) (broad.comp t) (thin.comp t)
    (fun _ => unit _) (fun _ => pos _) (lim.comp adv) (fun _ => pos _) c
  obtain ⟨n,g⟩ := full.exists
  exact fail n g.1

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
