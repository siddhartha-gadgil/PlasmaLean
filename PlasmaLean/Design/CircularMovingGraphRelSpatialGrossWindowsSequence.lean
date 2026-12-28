/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsApproximation

/-! # Recovery of the full microscopic action along every shrinking resolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}

theorem action_limit {d : ℕ → ℝ} {T : ℕ → Finset Space}
    {f : ℕ → Space → Space → ℝ} {u : ∀ k, ∀ v : T k, Segments D y i (f k v) v (d k)}
    (l : Enclosed D y i) (a : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p)
    (b : Tendsto d atTop (𝓝 0))
    (p : ∀ k, Resolved D y i (d k) (T k) h (f k) (u k)) :
    Tendsto (fun k => ∑ v : T k, (u k v).action) atTop (𝓝 (microscopic D y i h)) := by
  have q (k : ℕ) := (p k).partition.approximation (u k) l a n
  have m : Tendsto (fun k => d k^2 * occupancy D y i h) atTop (𝓝 0) := by
    simpa using (b.pow 2).mul_const (occupancy D y i h)
  have j := squeeze_zero (fun k => (q k).1) (fun k => (q k).2) m
  simpa using (tendsto_const_nhds (x:=microscopic D y i h)).sub j

end Gross.Windows

namespace Device
open Gross.Windows Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}


theorem Record.enclosed (rec : d.Record p o draw E₀ B₀ Z F r) (i : Fin 4) :
    Enclosed p.E r.system i :=
  ⟨rec.admitted.energy.1,rec.momentum_region i⟩

/-- Each finite resolution samples the exact phase distribution. Its
segment action converges to the microscopic speed-squared integral.
This assertion does not require endpoint identifications across windows. -/
theorem Record.microscopic_limit (rec : d.Record p o draw E₀ B₀ Z F r)
    {δ : ℕ → ℝ} (k : ∀ j, 0 < δ j) (b : Tendsto δ atTop (𝓝 0)) :
    ∃ S : ℕ → Finset Space, (∀ j, Cover (S j) (δ j)) ∧
      ∀ (i : Fin 4) (h : Space → ℝ), ContDiff ℝ ∞ h → (∀ q, 0 ≤ h q) →
        ∃ u : ∀ j, ∀ v : S j, Segments p.E r.system i
            (Gross.Windows.weight (k j) i (S j) h v) v (δ j),
          (∀ j, Resolved p.E r.system i (δ j) (S j) h (Gross.Windows.weight (k j) i (S j) h) (u j)) ∧
          Tendsto (fun j => ∑ v : S j, (u j v).action) atTop (𝓝 (Gross.Windows.microscopic p.E r.system i h)) := by
  choose S a using fun j => rec.resolved (k j)
  refine ⟨S,fun j => (a j).1,?_⟩
  intro i h s n
  choose u m using fun j => (a j).2 i h s n
  exact ⟨u,m,action_limit (rec.enclosed i) s n b m⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
