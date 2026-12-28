/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelToroidalResponse
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticFamily

/-! # Small toroidal current uniformly in time and closed probe -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator


open scoped NNReal
variable {τ b ρ Λ δ : ℝ} {κ : ℝ≥0}

def AllResponses (d : Device τ b) (ρ ε δ Λ : ℝ) : Prop :=
  ∀ {c : ℝ} {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ},
    Sample.Singular L rate →
    ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol,
      Response r turn (δ * |linkedSI d ε Λ|) ∧
      ∀ G, Annular G d.W ρ → Response r G (δ * |linkedSI d ε Λ|)

theorem Shape.responses (d : Device τ b) (pt : 0 < τ) (pr : 0 < ρ)
    (sh : Shape κ ρ d.v d.H) (he : 0 < ε) (pδ : 0 < δ)
    (large : threshold τ ε δ ρ ρ κ < d.l) :
    ∀ᶠ Λ : ℝ in atTop, AllResponses d ρ ε δ Λ := by
  have pk : 0 < 2*π*ρ*ρ / pulsePermeability := by have := pulsePermeability_pos; positivity
  unfold threshold at large
  have b := ((div_lt_iff₀ pk).mp large).trans_le
    ((mul_comm d.l _).le.trans (linked_amplitude d pr sh))
  obtain ⟨b₁,b₂⟩ := max_lt_iff.mp b
  have nz := abs_pos.mp ((div_pos pt pδ).trans b₁)
  have small : ratio ε (twoFaceCost κ) ρ (linked d.v d.H pulsePermeability) < δ := by
    rw [ratio,div_lt_iff₀ (mul_pos pr (abs_pos.mpr nz))]
    exact ((div_lt_iff₀ (mul_pos pδ pr)).mp b₂).trans_eq (by ring)
  filter_upwards [sh.all_closed d.wall pr le_rfl,eventually_ge_atTop 26] with Λ a le
  have s : carrierSI * twoFaceCost κ / ρ * (SI.light*Λ) < δ * |linkedSI d ε Λ| := by
    rw [← ratio_identity he pr (mul_pos light_pos a.1) nz]
    exact mul_lt_mul_of_pos_right small (abs_linkedSI_pos d he a.1 nz)
  intro c x y P P₀ R N Q L C tol sensors rate sg run
  have f := fun (G : Space → Space) (g : Annular G d.W ρ) =>
    response run d.wall he sg (PlanarResponse.Opening.density_meas run) pr a
      (sh.collar le) g s
  exact ⟨f turn (turn_annular pr),f⟩

/-- Choose one amplitude for the entire family of normalized closed
probes, retaining all meridian, pressure and burn conclusions. -/
theorem toroidal_family (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Rel.Kernel.Preparation) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ CompleteWall d.a pulsePermeability b d.v d.H ∧
        d.TenSeconds ∧ d.RobustBurn ∧ d.NetScenarios ∧ Synchronized d h U ε δ ∧
        ∃ r : ℝ, 0 < r ∧ ∀ᶠ Λ : ℝ in atTop,
          MagneticBall d ρ Λ ∧ MagneticTube d r Λ ∧ RelativeDesign d h ε δ Λ ∧
          PopulationAt d.v U Λ ∧ AllResponses d ρ ε δ Λ := by
  obtain ⟨a,K,ρ,h,U,pr,ph,pu,w⟩ := magnetic_family pt pb
  refine ⟨a,ρ,h,U,pr,ph,pu,?_⟩
  intro ε δ he pδ M
  obtain ⟨d,ea,big,_,full,sh,_,ten,burn,net,sync,r,p,t⟩ :=
    w ε δ he pδ (max M (threshold τ ε δ ρ ρ K))
  obtain ⟨big,large⟩ := max_lt_iff.mp big
  refine ⟨d,ea,big,full,ten,burn,net,sync,r,p,?_⟩
  filter_upwards [t,sh.responses d pt pr he pδ large] with Λ v a
  exact ⟨v.1,v.2.1,v.2.2.1,v.2.2.2,a⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
