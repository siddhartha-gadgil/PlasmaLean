/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxCurrent

/-! # Angular relaxation with constants chosen before the run -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε : ℝ} (d : Device τ b)
    (x : Zone d.a c 1) (y : Zone d.a c 0.9) (P : Parameters)
    (P₀ R N Q : ℝ) {V₀ E₀ δ : ℝ}

open CollarEnergy

/-- The kinetic energy and volume estimates hold simultaneously for
every admissible unperturbed trajectory at every sufficiently large size. -/
theorem budgets (h : Reference d x y ε P P₀ R N Q) (pm : 0 ≤ P.A+10*N) :
    ∃ V₀ E₀, 0 ≤ V₀ ∧ 0 ≤ E₀ ∧ ∀ᶠ Λ : ℝ in atTop,
    ∀ {L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}, (∀ i, 0 ≤ α i) →
    ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ,
      Budget r V₀ E₀ := by
  obtain ⟨V,p,k⟩ := volume_bound d
  obtain ⟨D,r,g⟩ := CollarEnergy.area d x y ε P P₀ R N Q h pm
  refine ⟨V,D,p.le,r,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),k,g] with Λ l v e L C s α pos u
  exact ⟨pos,l,v,e pos u⟩

/-- A vector-valued probe may be arbitrary off the current support.
The geometric restriction on the support is a single fixed direction
with a smooth spatial weight of bounded size and slope. -/
theorem signed (h : Reference d x y ε P P₀ R N Q) (pm : 0 ≤ P.A+10*N)
    (E : Space) (pb : 0 ≤ B) (ps : 0 < δ) :
    ∃ F : Fin 6 → ℝ, (∀ i, 0 < F i) ∧ ∀ᶠ Λ : ℝ in atTop,
    ∀ {L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}, (∀ i, F i ≤ α i) →
    ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ),
    ∀ {a}, Probe a B → ∀ A : Space → Space,
    EqOn A (fun z => a z • E) (collar d.v Λ 13) →
    ∀ t ∈ Icc (0:ℝ) 10, |Conduction.current r A t| ≤ δ * Λ^2 := by
  obtain ⟨_,_,pv,pe,k⟩ := budgets d x y P P₀ R N Q h pm
  obtain ⟨F,pf,l⟩ := current d x y P P₀ R N Q E ε pm pb pv pe ps
  refine ⟨F,pf,?_⟩
  filter_upwards [k] with Λ b L C s α f r
  exact l f r (b (fun i => (pf i).le.trans (f i)) r)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
