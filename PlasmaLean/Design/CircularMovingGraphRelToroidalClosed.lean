/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelToroidalAngle

/-! # All normalized closed probes on the same toroidal neighborhood -/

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
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}

variable {κ : ℝ≥0} {h ρ Λ : ℝ}

/-- Uniform control is required only near the occupied region. -/
def Annular (G : Space → Space) (W : Set Space) (h : ℝ) : Prop :=
  let Ω := W ∩ {z | h^2 < r2 z}
  ContDiffOn ℝ 2 G Ω ∧ (∀ z ∈ Ω, fieldCurl G z = 0) ∧
    ∀ z ∈ Ω, ‖G z‖ ≤ (2*h)⁻¹

theorem turn_annular (ph : 0 < h) : Annular turn W h := by
  let Ω := W ∩ {z | h^2 < r2 z}
  have sub : Ω ⊆ Design.RationalStellarator.domain :=
    fun _ hz => lt_trans (by positivity : 0 < h ^ 2) hz.2
  refine ⟨turn_harmonic.contDiffOn.mono sub,
    fun _ hz => turn_harmonic.curl_eq_zero _ (sub hz),?_⟩
  intro z hz
  have p : 0 < r2 z := sub hz
  have d : h < √(r2 z) := (Real.lt_sqrt ph.le).mpr hz.2
  rw [turn_norm z p,← mul_inv]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  nlinarith [Real.pi_gt_three]

def AllClosed (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space) (h Λ : ℝ) : Prop :=
  0 < Λ ∧ ∀ G, Annular G W h →
    (∃ A, (∀ z ∉ W, A z = 0) ∧ Probe v Λ (scale Λ A) ∧
      EqOn (scale Λ A) (scale Λ G) (carrier v Λ)) ∧
    ∀ z ∈ MeteredRun.collar v (SI.light*Λ) (SI.light*13),
      ‖scale (SI.light*Λ) G z‖ ≤ (2*h*(SI.light*Λ))⁻¹

theorem Shape.all_closed (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (sh : Shape κ ρ v H) (p : 0 < h) (le : h ≤ ρ) :
    ∀ᶠ Λ : ℝ in atTop, AllClosed v W h Λ := by
  let rho := fun z : Space => z 0 ^ 2 + z 1 ^ 2
  have cr : Continuous rho := by unfold rho; fun_prop
  let Ω := W ∩ {z | h^2 < rho z}
  have op : IsOpen Ω := w.wall.op.inter (isOpen_lt continuous_const cr)
  have sub : closure (core v.S v.w) ⊆ Ω :=
    fun _ hz => ⟨w.gap hz,(Real.lt_sqrt p.le).mp (le.trans_lt (sh.axis_floor _ hz))⟩
  obtain ⟨δ,pδ,ext⟩ := reference_exists op (W:=W) inter_subset_left sub
  obtain ⟨d,pd,inside⟩ := v.dom.co.exists_cthickening_subset_open op sub
  filter_upwards [eventually_gt_atTop 0,carrier_eventually v pδ,carrier_eventually v pd]
    with Λ pl c k
  refine ⟨pl,?_⟩
  intro G g
  obtain ⟨A,a⟩ := ext G g.1 g.2.1
  refine ⟨⟨A,a.supp,a.ready pl c⟩,?_⟩
  intro z hz
  rw [collar_scale] at hz
  have m : Spatial.back z ∈ carrier v Λ :=
    carrier_contains v pl (cthickening_mono (by norm_num : (13:ℝ) ≤ 23) _ hz)
  have pz : Dilation.back (SI.light*Λ) z ∈ Ω := by
    rw [← CompleteRun.scale_back]
    exact inside (k m)
  have px := light_pos
  rw [scale,norm_smul,Real.norm_of_nonneg (by positivity),mul_inv (2*h),mul_comm]
  exact mul_le_mul_of_nonneg_right (g.2.2 _ pz) (by positivity)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
