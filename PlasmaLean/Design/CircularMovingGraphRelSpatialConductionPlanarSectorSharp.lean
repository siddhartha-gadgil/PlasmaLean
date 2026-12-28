/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorJoint

/-! # A positive-measure family of signed sharp cuts during the opening -/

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

namespace Meridian
open Cuts

variable (m : BodyMask w)
    (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol)

/-- Net physical conduction across a sharp half-plane up to h seconds, in coulombs. -/
def net (h θ : ℝ) := ∫ t in Ioc 0 h, sectionCurrent (densitySI r t) θ

/-- Measured relative to one fixed active winding, in seconds. -/
def ratio (i : Fin w.n) (h θ : ℝ) := net r h θ / w.windingAmp ε Λ i

theorem net_mean (pe : 0 < ε) (pl : 0 < Λ)
    (k : EqOn (Conduction.scale Λ m.meanField) (Conduction.scale Λ angularUnit) (carrier w.v Λ))
    {h : ℝ} (hh : h ≤ 10) (i : Fin w.n) :
    IntegrableOn (ratio r i h) angles ∧
    (∫ t in Ioc 0 h, detectorRatio r m.meanField i t) =
      (2*π)⁻¹ * ∫ θ in angles, ratio r i h θ := by
  have j := section_int m r pe pl k hh
  refine ⟨j.integral_prod_right.div_const _,?_⟩
  have d : (∫ t in Ioc 0 h, currentSI r m.meanField t) =
      (2*π)⁻¹ * ∫ θ in angles, net r h θ := by
    unfold net
    rw [← integral_integral_swap j,←integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht =>
      (mean_SI m r pe pl k ⟨ht.1.le,ht.2.trans hh⟩).2)
  unfold ratio detectorRatio
  rw [integral_div,integral_div,d,mul_div_assoc]

private theorem above {f : ℝ → ℝ} (a : IntegrableOn f angles)
    {B : ℝ} (lo : B < (2*π)⁻¹ * ∫ θ in angles, f θ) :
    ∃ᵐ θ ∂volume.restrict angles, B < f θ := by
  by_contra! h
  have b := integral_mono_ae a (integrable_const B) h
  rw [setIntegral_const,angles,volume_real_Ioo,sub_neg_eq_add,← two_mul,
    max_eq_left two_pi_pos.le,smul_eq_mul] at b
  exact (not_lt.mpr b) ((lt_inv_mul_iff₀ two_pi_pos).mp lo)

/-- The sharp cuts exceeding the signed lower threshold have strictly
positive angular measure. In particular the effect cannot come from
isolated exceptional traces. No particular angle is prescribed. -/
def SharpSignal (i : Fin w.n) (h : ℝ) : Prop :=
  ∃ᵐ θ ∂volume.restrict angles,
    IntegrableOn (fun t => sectionCurrent (densitySI r t) θ) (Ioc 0 h) ∧
    0 < signedCoefficient w x y ε i * ratio r i h θ ∧
    relativeLower w x ε i 0 * h^3 < |ratio r i h θ|

theorem sharp (pe : 0 < ε) (pl : 0 < Λ)
    (k : EqOn (Conduction.scale Λ m.meanField) (Conduction.scale Λ angularUnit) (carrier w.v Λ))
    {i : Fin w.n} (pi : w.amps i ≠ 0) {δ : ℝ} (g : DetectorSignal r m.meanField i δ h) :
    SharpSignal r i h := by
  have hh := g.time.2.trans (show (1:ℝ) ≤ 10 by norm_num)
  obtain ⟨a,e⟩ := net_mean m r pe pl k hh i
  let B := signedCoefficient w x y ε i
  let u := relativeLower w x ε i 0 * h^3
  have nz : B ≠ 0 := (mul_ne_zero_iff.mp g.sign.ne').1
  have pos := abs_pos.mpr nz
  have bu : 0 < u := mul_pos (relativeLower_pos w x pe pi 0) (pow_pos g.time.1 _)
  have l : |B| * u < (2*π)⁻¹ * ∫ θ in angles, B * ratio r i h θ := by
    rw [integral_const_mul,mul_left_comm (2*π)⁻¹ B,← e]
    unfold B
    rw [← abs_of_pos g.sign,abs_mul]
    exact mul_lt_mul_of_pos_left g.conduction pos
  have j := section_int m r pe pl k hh
  refine ((above (a.const_mul B) l).and_eventually j.prod_left_ae).mono ?_
  intro θ z
  have b := (mul_pos pos bu).trans z.1
  refine ⟨z.2,b,(mul_lt_mul_iff_right₀ pos).mp ?_⟩
  rw [← abs_mul,abs_of_pos b]
  exact z.1

end Meridian

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
