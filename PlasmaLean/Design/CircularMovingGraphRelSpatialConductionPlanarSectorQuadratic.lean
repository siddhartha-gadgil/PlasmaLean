/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorPulseBound

/-! # Uniform quadratic polarization and absolute-current bounds in SI units -/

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

/-- Relative to any active winding, both the integrated absolute change
of the observed current and the resulting electric displacement have the
same quadratic envelope. -/
structure SectorQuadratic (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ)
    (a : MeridionalForm w)
    (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol)
    (i : Fin w.n) (S K δ : ℝ) : Prop where
  difference : SectorDifference m p θ a r i (sectorCost w i ε par N L K δ)
  absolute : ∀ t ∈ Icc (0:ℝ) 10,
    (∫ z in Ioc 0 t, |detectorRatio r (m.raw p θ) i z -
      detectorRatio r (m.corrected p θ a) i z|) ≤ |pressureUnit / w.amps i| * (S*K*t^2 + δ)
  polarization : ∀ t ∈ Icc (0:ℝ) 10,
    |detectorCharge r (m.correction p θ a) i t| ≤ |pressureUnit / w.amps i| * (S*K*t^2 + δ)

/-- No condition on the angular aperture besides keeping the profile
fixed as the device is dilated. No smallness of the winding ratios is
needed. The coefficient precedes all directional choices. -/
theorem Prepared.angular_cost (prep : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α) :
    ∃ S ≥ (0:ℝ), ∀ {K : ℝ}, 0 ≤ K →
      (∀ q ∈ angularBox, |normalFlux w.Ψ w.i q| ≤ K) →
      (∀ q ∈ angularBox, |normalFlux w.Ψ w.o q| ≤ K) →
      ∀ (m : BodyMask w) {ρ : ℝ} (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w),
      ∀ δ > (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
      ∀ tol, |tol| ≤ η → ∀ C, ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W C Λ tol,
        ∀ i, SectorQuadratic m p θ a r i S K δ := by
  obtain ⟨S,pS,h⟩ := prep.absolute_cost
  refine ⟨S,pS,?_⟩
  intro K pk fi fo m ρ p θ a δ pd
  obtain ⟨η,pe,b⟩ := h pk fi fo m p θ a δ pd
  refine ⟨η,pe,?_⟩
  filter_upwards [b,m.sector_difference (x:=x) (y:=y) p θ a prep.pe par N L fi fo pd,
    m.prepared_sector p θ a,eventually_gt_atTop (0:ℝ)] with Λ y z k pl tol u C r i
  have absBound (t : ℝ) (ht : t ∈ Icc 0 10) :
      (∫ s in Ioc 0 t, |detectorRatio r (m.correction p θ a) i s|) ≤
        |pressureUnit / w.amps i| * (S*K*t^2 + δ) := by
    simp_rw [detector_eq r _ prep.pe pl,abs_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (y tol u C r t ht) (abs_nonneg _)
  refine ⟨z r i,?_,?_⟩
  · intro t ht
    simp_rw [← m.current_split p θ a r prep.pe pl]
    exact absBound t ht
  intro t ht
  rw [detector_balance r _ prep.pe pl k.2.2 (m.correction_reference p θ a).supp i ht,
    abs_neg,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (absBound _ ht)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
