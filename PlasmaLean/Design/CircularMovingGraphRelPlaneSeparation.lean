/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneContinuity

/-! # Keeping the forward and backward halves apart -/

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

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


variable {κ : ℝ≥0} {ρ d h : ℝ}

def SeparatedBand (v : TraceVacuum l j A₀ B₀ D₀ E₀) (d h : ℝ) : Prop :=
  ∀ z ∈ MeteredRun.collar v d (SI.light*13), z 1 ∈ Ioo (-h) h → 1 < |z 0|

private theorem boundary_radius (sh : Shape κ ρ v H) (pd : 0 < d) {z : Space}
    (m : z ∈ frontier (Dilation.back d ⁻¹' core v.R v.z) ∪
      frontier (Dilation.back d ⁻¹' core v.S v.w)) :
    d*ρ < |z 0| + |z 1| := by
  rw [frontier_scale pd,frontier_scale pd] at m
  have a : Dilation.back d z ∈ closure (core v.S v.w) := by
    rcases m with l|l
    · exact closure_mono v.dom.nested (frontier_subset_closure l)
    exact frontier_subset_closure l
  have b := sh.axis_floor _ a
  have e (y : Space) : √(r2 y) ≤ |y 0| + |y 1| := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    unfold r2
    nlinarith [sq_abs (y 0),sq_abs (y 1),mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1))]
  have r := b.trans_le (e _)
  simp only [Dilation.back,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos pd,
    ← mul_add] at r
  exact (lt_inv_mul_iff₀ pd).mp r

theorem Shape.separated_band (sh : Shape κ ρ v H) (p : 0 < ρ) (h : ℝ) :
    ∀ᶠ Λ in atTop, SeparatedBand v (SI.light*Λ) h := by
  let L := SI.light*13 + 1
  have s := light_pos
  have l : 0 < L := by unfold L; positivity
  filter_upwards [eventually_gt_atTop ((1+h+2*L)/(SI.light*ρ)),
    eventually_gt_atTop 0] with Λ t u z hz m
  obtain ⟨y,hy,dy⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' l (by unfold L; linarith : SI.light*13 < L) _ hz)
  have a := boundary_radius sh (mul_pos s u) hy
  have b (i : Fin 3) : |y i| ≤ |z i| + L := by
    have e := (PiLp.dist_apply_le z y i).trans dy.le
    rw [Real.dist_eq,abs_sub_comm] at e
    have k := (abs_sub_abs_le_abs_sub (y i) (z i)).trans e
    linarith
  have r := (div_lt_iff₀ (mul_pos s p)).mp t
  linarith [b 0,b 1,abs_lt.mpr m]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
