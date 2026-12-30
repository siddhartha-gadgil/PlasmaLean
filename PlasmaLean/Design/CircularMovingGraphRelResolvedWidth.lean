/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedDiagonal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFamily

/-! # Choosing one fixed smooth layer before taking the weak limit -/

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

/-- Initial-data compactness and isotropic homogeneous evolution.
This hypothesis involves no three-dimensional trajectory. -/
def Family.Limits (b : Family J x e K₀ T) (L F : ℝ) (hi : Rel.Collision.A+7000 ≤ F) : Prop :=
  ∀ {w Λ : ℕ → ℝ} {S : ℕ → Space → Space →ₗ[ℝ] Space},
    (∀ n, 0 < w n) → (∀ n, 0 < Λ n) →
    Tendsto Λ atTop atTop → Tendsto w atTop atTop →
    Tendsto (fun n => w n / Λ n) atTop (𝓝 0) →
    (∀ n, Correction J (w n / Λ n) K₀ (S n)) →
    ∀ a : ∀ n, Profile J x e (w n) (Λ n) b.Rₘ b.C b.K b.D (S n),
    HasCells v.a (Sensors.radial _ b.box F hi) b.P T L b.Q (fun n => (a n).data.total)

theorem Family.span (pt : 0 < T) (ql : b.Q < L)
    {X : ℝ} (px : 0 ≤ X) (slack : b.Q + T*(‖charges e‖ * X) < L)
    (bd : LaunchCap.Bounds v.v v.H C₀) (sg : Pulse.Sample.Singular L rate)
    (p : Prior v e T pt.le b.P b.P₀ b.R b.N b.Q L (Sensors.radial _ b.box F hi) h C₀ X)
    (cells : b.Limits L F hi)
    {ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    (unit : ∀ n, (k n).UnitAt (ε n)) (pos : ∀ n, 0 < ε n) (ph : ∀ n, ε n ≤ 1)
    (lim : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ w in atTop, ∀ᶠ Λ in atTop, ∀ᶠ n in atTop,
      ∀ pw : 0 < w, ∀ pl : 0 < Λ, ∀ S, Correction J (w/Λ) K₀ S →
      ∀ a : Profile J x e w Λ b.Rₘ b.C b.K b.D S,
      ∀ r : Run v pw pl e T pt.le b.P b.P₀ b.R b.N b.Q L (Sensors.radial _ b.box F hi)
        a.data.total (k n) h (ε n), r.time = T := by
  apply diagonal
  intro w Λ m _ _ large broad thin advance
  by_contra! bad
  obtain ⟨φ,mono,short⟩ := extraction_of_frequently_atTop bad
  choose pw pl S corr a r fail using short
  have t := mono.tendsto_atTop
  have u := advance.comp t
  have c := cells pw pl (large.comp t) (broad.comp t) (thin.comp t) corr a
  have full := p.full (k:=k ∘ m ∘ φ) (ε:=ε ∘ m ∘ φ) (δ:=ε ∘ m ∘ φ)
    (f₀:=fun j => (a j).data.total) (pw:=pw) (pΛ:=pl)
    px slack bd pt ql sg r (large.comp t) (broad.comp t) (thin.comp t)
    (fun _ => unit _) (fun _ => pos _) (fun _ => ph _) (lim.comp u) (fun _ => pos _) c
  obtain ⟨n,g⟩ := full.exists
  exact fail n g.1

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
