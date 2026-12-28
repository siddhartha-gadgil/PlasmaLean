/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSectionShadow

/-! # An integrable bound common to all parallel slices -/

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
open Flights GraphMetric.Dilation

namespace Sections

def faceCost (κ : ℝ≥0) (ρ h : ℝ) :=
  4*(2*π+1)*(1 + (spanCost κ ρ (h+1) * (1 + SI.light))^2)^2 * (∫ z, radial z)

theorem faceCost_nonneg (κ : ℝ≥0) (ρ h : ℝ) : 0 ≤ faceCost κ ρ h :=
  mul_nonneg (by positivity) (integral_nonneg radial_nonneg)

variable {κ : ℝ≥0} {ρ d h : ℝ} {R Z : ℝ → ℝ → ℝ}

theorem face_bound (u : PolarCover κ (range (torusMap R Z)))
    (j : EmbeddedTorus R Z) (p : 0 < ρ)
    (floor : ∀ x ∈ frontier (core R Z), ρ ≤ √(r2 x))
    (pd : 1 ≤ d) (ph : 0 ≤ h) :
    ∃ g : Cone.Tangent → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x) ≤ faceCost κ ρ h * d ∧
      ∀ x : Cone.Tangent, ∀ s ∈ Ioo (-SI.light) SI.light,
        slice (x,s) ∈ cthickening h (frontier (Dilation.back d ⁻¹' core R Z)) → 1 ≤ g x := by
  obtain ⟨n,z,b,t⟩ := u.meridian j p floor pd ph (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
  let B := (1 + (spanCost κ ρ (h+1) * (1 + SI.light))^2) ^ 2
  have pB : 0 ≤ B := sq_nonneg _
  let G (i : Fin n × Fin 4) (x : Cone.Tangent) := B * radial (x-shadow (z i))
  have l (i) : Integrable (G i) := (radial_integrable.comp_sub_right _).const_mul _
  have q (i) (x) : 0 ≤ G i x := mul_nonneg pB (radial_nonneg _)
  refine ⟨fun x => ∑ i, G i x,integrable_finsetSum _ (fun i _ => l i),
    fun x => Finset.sum_nonneg (fun i _ => q i x),?_,?_⟩
  · rw [integral_finsetSum _ (fun i _ => l i)]
    simp only [G,integral_const_mul,integral_sub_right_eq_self,Finset.sum_const,
      Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    have k := mul_le_mul_of_nonneg_right b
      (show 0 ≤ 4*(B * ∫ x, radial x) from mul_nonneg (by norm_num)
        (mul_nonneg pB (integral_nonneg radial_nonneg)))
    unfold faceCost
    dsimp only [B] at *
    linarith only [k]
  intro x s hs hx
  obtain ⟨i,e⟩ := t (slice (x,s)) hx
  have a := (distance_shadow _ _ _).trans e
  rw [transverse,cos_zero,sin_zero,mul_one,mul_zero,sub_zero,slice_one] at a
  have v := a.trans (mul_le_mul_of_nonneg_left (add_le_add_right (abs_lt.mpr hs).le 1)
    (spanCost_pos κ p (show 0 < h+1 by positivity)).le)
  exact (radial_lower v).trans (Finset.single_le_sum (f:=fun k => G k x)
    (fun k _ => q k x) (Finset.mem_univ i))

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
