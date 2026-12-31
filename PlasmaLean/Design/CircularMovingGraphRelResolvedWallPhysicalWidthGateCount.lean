/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthGateScale
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCurrent
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelData

/-! # Launch densities of deuterons, tritons and electrons -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

variable {H N θ : ℝ}

theorem local_counts (d : Loaded b W S w Λ) :
    ∀ᵐ z, let X := atPoint d.profile.data.total z
          let k := J.state w Λ (S (w / Λ))
          let n := (calibrated x).number (k.scale z) (k.pressure z) (k.stress z)
          rawCount X 2 = n ∧ rawCount X 0 = n / 2 ∧ rawCount X 1 = n / 2 := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law] with z j k
  let K := J.state w Λ (S (w / Λ))
  let a := calibrated x
  let l := K.scale z
  have e (i : Fin 6) :
      rawCount (atPoint d.profile.data.total z) i =
        ∫ p : Space, launch x (Spatial.chargeUnit ε) K (z,i,p) :=
    integral_congr_ae (species_ae (j.trans k) i)
  obtain ⟨s,-⟩ := scalar_data J (T:=S (w / Λ)) d.length w z
  have h : 0 < l := (cold_range (Mollifier.range (div_pos d.width d.length)
    (outsideRegion v) (Λ⁻¹ • z))).1.trans_eq s.symm
  let t := a.moments l
  have bnd := a.counts h (a.number l (K.pressure z) (K.stress z))
    (t.deuteron (Spatial.chargeUnit ε) l (K.current z))
    (t.electron (Spatial.chargeUnit ε) l (K.current z)) (t.adjust weights l) (axes (K.stress z))
  exact ⟨(e 2).trans bnd.2.2,(e 0).trans bnd.1,(e 1).trans bnd.2.1⟩

/-- Tests at a reference point. The pressure need only be bounded
locally, independently of the choice of its extension elsewhere. -/
theorem launch_number (d : Loaded b W S w Λ) (e : M * (w / Λ) ≤ 1 / 128)
    (z : Space) (m : 0 ≤ H)
    (j : J.pressure (w / Λ) (Λ⁻¹ • z) ≤
      H * fraction (w / Λ) (outsideRegion v) (Λ⁻¹ • z))
    (a : let t := fraction (w / Λ) (outsideRegion v) (Λ⁻¹ • z)
         t / (cold t) ^ 2 ≤ C) :
    let k := J.state w Λ (S (w / Λ))
    (calibrated x).number (k.scale z) (k.pressure z) (k.stress z) ≤ 129 * H / 4096 * C := by
  have p := div_pos d.width d.length
  have t := Mollifier.range p (outsideRegion v) (Λ⁻¹ • z)
  have n := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 28.8) t.1).trans
    (pressure_min J p (Λ⁻¹ • z))
  obtain ⟨u,f⟩ := scalar_data J (T:=S (w / Λ)) d.length w z
  dsimp only
  rw [u,f]
  exact number_bound x (cold_range t) n e (d.stress.bound _) m j a

theorem charge_gate (d : Loaded b W S w Λ) (e : M * (w / Λ) ≤ 1 / 128)
    {A : Set Space}
    (a : ∀ z ∈ A, fraction (w / Λ) (outsideRegion v) z ≤ 0.6)
    (j : ∀ z ∈ A, J.pressure (w / Λ) z ≤ 31.75 * fraction (w / Λ) (outsideRegion v) z) :
    Quiet d A := by
  filter_upwards [local_counts d] with z t
  intro m
  have s : Λ⁻¹ • z ∈ A := m
  have p := div_pos d.width d.length
  have l := launch_number d e z (by norm_num : (0 : ℝ) ≤ 31.75) (j _ s)
    (C:=0.6) (by rw [← tempered_eq]; exact temper_gate (Mollifier.range p _ _) (a _ s))
  exact t.1.le.trans (l.trans (by norm_num))

theorem fuel_bound (d : Loaded b W S w Λ) (e : M * (w / Λ) ≤ 1 / 128)
    (m : 0 ≤ H)
    (j : ∀ z, J.pressure (w / Λ) z ≤ H * fraction (w / Λ) (outsideRegion v) z) :
    FuelLimit d (129 * H / 4096) := by
  refine ⟨by positivity,?_⟩
  filter_upwards [local_counts d] with z t i a
  have p := div_pos d.width d.length
  have g := Mollifier.range p (outsideRegion v) (Λ⁻¹ • z)
  have l := launch_number d e z m (j _) (C:=1) (by
    dsimp only
    rw [← tempered_eq]
    have u := temper_bounds g
    have a := u.1
    exact (div_le_div_of_nonneg_left g.1 (pow_pos a 5)
      (pow_le_pow_of_le_one a.le u.2 (by norm_num : 2 ≤ 5))).trans (temper_cap g))
  rw [mul_one] at l
  rcases a with rfl | rfl
  · exact t.2.1.le.trans (div_le_div_of_nonneg_right l (by norm_num))
  exact t.2.2.le.trans (div_le_div_of_nonneg_right l (by norm_num))

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
