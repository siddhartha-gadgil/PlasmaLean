/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAxialBell
public import PlasmaLean.Design.CircularMovingGraphRelAxialCover

/-! # Linear growth of the weighted volume of a single collar -/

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


def ringCost (κ : ℝ≥0) (ρ h : ℝ) :=
  4*(2*π+1)*bellCost (spanCost κ ρ (h+1))^2 * (∫ z, bell z)

theorem ringCost_nonneg (κ : ℝ≥0) (ρ h : ℝ) : 0 ≤ ringCost κ ρ h :=
  mul_nonneg (by positivity) (integral_nonneg bell_nonneg)

variable {κ : ℝ≥0} {ρ d φ h : ℝ} {R Z : ℝ → ℝ → ℝ}

theorem PolarCover.estimate (u : PolarCover κ (range (torusMap R Z)))
    (j : EmbeddedTorus R Z) (p : 0 < ρ)
    (floor : ∀ x ∈ frontier (core R Z), ρ ≤ √(r2 x))
    (pd : 1 ≤ d) (ph : 0 ≤ h) (f : φ ∈ Icc 0 π) :
    ∃ g : Space → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x) ≤ ringCost κ ρ h * d ∧
      ∀ x ∈ cthickening h (frontier (Dilation.back d ⁻¹' core R Z)),
        beam φ (Spatial.back x) ≤ g x := by
  obtain ⟨n,z,b,t⟩ := u.meridian j p floor pd ph f
  let B := bellCost (spanCost κ ρ (h+1)) ^ 2
  have pB : 0 ≤ B := sq_nonneg _
  let G (i : Fin n × Fin 4) (x : Space) := B * bell (x-z i)
  have l (i) : Integrable (G i) := (bell_integrable.comp_sub_right _).const_mul _
  have q (i) (x) : 0 ≤ G i x := mul_nonneg pB (bell_nonneg _)
  refine ⟨fun x => ∑ i, G i x,integrable_finsetSum _ (fun i _ => l i),
    fun x => Finset.sum_nonneg (fun i _ => q i x),?_,?_⟩
  · rw [integral_finsetSum _ (fun i _ => l i)]
    simp only [G,integral_const_mul,integral_sub_right_eq_self,Finset.sum_const,
      Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    have k := mul_le_mul_of_nonneg_right b
      (show 0 ≤ 4*(B * ∫ x, bell x) from mul_nonneg (by norm_num)
        (mul_nonneg pB (integral_nonneg bell_nonneg)))
    unfold ringCost
    dsimp only [B] at *
    linarith only [k]
  intro x hx
  obtain ⟨i,e⟩ := t x hx
  exact (beam_le_bell e).trans (Finset.single_le_sum (f:=fun k => G k x)
    (fun k _ => q k x) (Finset.mem_univ i))

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
