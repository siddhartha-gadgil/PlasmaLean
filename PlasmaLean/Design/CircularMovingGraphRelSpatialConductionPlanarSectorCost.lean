/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorBound

/-! # An aperture-independent SI bound on the ungauged polarization correction -/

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

/-- The bound depends only on the maximum geometric normal flux,
reference winding, kinetic cutoff data and chosen error margin. -/
def sectorCost (w : Device τ b) (i : Fin w.n) (ε : ℝ) (par : Parameters) (N L K δ : ℝ) :=
  |pressureUnit / w.amps i| * (densityCap ε par N L * K * (52*(2*π)) + δ)

structure SectorDifference (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ)
    (a : MeridionalForm w)
    (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol)
    (i : Fin w.n) (D : ℝ) : Prop where
  exact_primitive : ∀ t ∈ Icc (0:ℝ) 10,
    (∫ s in Ioc 0 t, detectorRatio r (m.raw p θ) i s) =
      (∫ s in Ioc 0 t, detectorRatio r (m.corrected p θ a) i s) -
        detectorCharge r (m.correction p θ a) i t
  exact_charge : ∀ t ∈ Icc (0:ℝ) 10, detectorCharge r (m.correction p θ a) i t =
    detectorCharge r (m.raw p θ) i t - detectorCharge r (m.corrected p θ a) i t
  derivative : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
    HasDerivAt (detectorCharge r (m.correction p θ a) i)
      (detectorRatio r (m.corrected p θ a) i t - detectorRatio r (m.raw p θ) i t) t
  current : ∀ t ∈ Icc (0:ℝ) 10,
    |detectorRatio r (m.raw p θ) i t - detectorRatio r (m.corrected p θ a) i t| ≤ D
  charge : ∀ t ∈ Icc (0:ℝ) 10, |detectorCharge r (m.correction p θ a) i t| ≤ D*t

namespace BodyMask
variable (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w)

theorem sector_difference (pe : 0 < ε) (par : Parameters) (N L : ℝ) {K : ℝ}
    (fi : ∀ q ∈ angularBox, |normalFlux w.Ψ w.i q| ≤ K)
    (fo : ∀ q ∈ angularBox, |normalFlux w.Ψ w.o q| ≤ K)
    {δ : ℝ} (small : 0 < δ) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {P₀ R₀ Q C tol : ℝ} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
      (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol) (i : Fin w.n),
      SectorDifference m p θ a r i (sectorCost w i ε par N L K δ) := by
  have b := m.correction_bound p θ a (densityCap_nonneg ε par N L) fi fo small
  filter_upwards [b,m.prepared_sector p θ a,eventually_gt_atTop (0:ℝ)]
    with Λ h k pl P₀ R₀ Q C tol s angle r i
  have bound (t : ℝ) (ht : t ∈ Icc 0 10) :
      |detectorRatio r (m.correction p θ a) i t| ≤ sectorCost w i ε par N L K δ := by
    rw [detector_eq r _ pe pl,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (h _ (density_at r t) (density_le r t) (density_off r ht)).le (abs_nonneg _)
  refine ⟨fun _ ht => m.primitive_split p θ a r pe pl k i ht,
    fun _ ht => m.charge_split p θ a r pe pl k i ht,m.displacement_split p θ a r pe pl k i,?_,?_⟩
  · intro t ht
    rw [← m.current_split p θ a r pe pl]
    exact bound _ ht
  intro t ht
  rw [detector_balance r _ pe pl k.2.2 (m.correction_reference p θ a).supp i ht,
    abs_neg,← Real.norm_eq_abs]
  have u : (volume.restrict (Ioc (0:ℝ) t)).real univ = t := by
    rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,Real.volume_real_Ioc,
      sub_zero,max_eq_left ht.1]
  nth_rw 2 [← u]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [Real.norm_eq_abs]
  exact bound _ ⟨hz.1.le,hz.2.trans ht.2⟩

end BodyMask

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
