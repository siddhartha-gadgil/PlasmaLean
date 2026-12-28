/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSplit

/-! # Exact signed polarization cost of returning to the ungauged angular current -/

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

def SectorReady (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w)
    (Λ : ℝ) : Prop :=
  Probe w.v Λ (Conduction.scale Λ (m.raw p θ)) ∧
  Probe w.v Λ (Conduction.scale Λ (m.corrected p θ a)) ∧
  Probe w.v Λ (Conduction.scale Λ (m.correction p θ a))
namespace BodyMask
variable (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w)

theorem prepared_sector : ∀ᶠ Λ in atTop, SectorReady m p θ a Λ := by
  filter_upwards [m.sector_ready p θ a,carrier_eventually w.v m.width,
    eventually_gt_atTop (0:ℝ)] with Λ l h pl
  exact ⟨l.1,l.2,((m.correction_reference p θ a).ready pl h).1⟩

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol)

/-- Integrated raw angular current is exactly the corrected reading
minus the electric displacement paired with the gradient potential. -/
theorem primitive_split (pe : 0 < ε) (pl : 0 < Λ) (k : SectorReady m p θ a Λ)
    (i : Fin w.n) {t : ℝ} (ht : t ∈ Icc 0 10) :
    (∫ s in Ioc 0 t, detectorRatio r (m.raw p θ) i s) =
      (∫ s in Ioc 0 t, detectorRatio r (m.corrected p θ a) i s) -
      detectorCharge r (m.correction p θ a) i t := by
  have d := m.raw_reference p θ
  have f := m.corrected_reference p θ a
  rw [detector_balance r _ pe pl k.2.2 (m.correction_reference p θ a).supp i ht]
  simp_rw [m.current_split p θ a r pe pl,
    integral_sub (detector_integrable r _ pe pl d.regular.continuous d.compact i t)
      (detector_integrable r _ pe pl f.regular.continuous f.compact i t)]
  ring

theorem charge_split (pe : 0 < ε) (pl : 0 < Λ) (k : SectorReady m p θ a Λ)
    (i : Fin w.n) {t : ℝ} (ht : t ∈ Icc 0 10) :
    detectorCharge r (m.correction p θ a) i t =
      detectorCharge r (m.raw p θ) i t - detectorCharge r (m.corrected p θ a) i t := by
  rw [detector_balance r _ pe pl k.1 (m.raw_reference p θ).supp i ht,
    detector_balance r _ pe pl k.2.1 (m.corrected_reference p θ a).supp i ht,
    m.primitive_split p θ a r pe pl k i ht]
  ring

theorem displacement_split (pe : 0 < ε) (pl : 0 < Λ) (k : SectorReady m p θ a Λ)
    (i : Fin w.n) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
      HasDerivAt (detectorCharge r (m.correction p θ a) i)
        (detectorRatio r (m.corrected p θ a) i t - detectorRatio r (m.raw p θ) i t) t := by
  filter_upwards [physical_displacement r w.wall pe pl k.2.2 (m.correction_reference p θ a).supp]
    with t h
  rw [← neg_sub,← m.current_split p θ a r pe pl,detectorRatio,← neg_div]
  exact h.div_const _

end BodyMask

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
