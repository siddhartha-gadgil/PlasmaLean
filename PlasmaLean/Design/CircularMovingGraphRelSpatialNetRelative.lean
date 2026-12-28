/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetInventory

/-! # Uniform signed transport divided by the actual initial inventory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Net

/-- Dividing this constant by the physical length gives a tolerance
per electron initially present. -/
def cost (A : Set Space) (M Y : ℝ) := 12*M*Y / (10^20*(volume.real A/2))

theorem cost_nonneg (A : Set Space) {M Y : ℝ} (pm : 0 ≤ M) (py : 0 ≤ Y) :
    0 ≤ cost A M Y :=
  div_nonneg (by positivity) (mul_nonneg (by positivity)
    (div_nonneg measureReal_nonneg (by positivity)))

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀}

/-- A small cut lies wholly within the protected plasma and thus has
zero transport. For every remaining cut the stock is at least half the
inner inventory. No geometric area estimate for the cut is required. -/
theorem relative {B bad E : Set Space} {U : ℝ → Set Space} {M Y Λ u : ℝ}
    {J : ℝ → Space → Space} (pl : 0 < Λ) (pm : 0 ≤ M) (py : 0 ≤ Y)
    (w : Tube (core v.R v.z) (core v.S v.w) B (SI.light*23) M (SI.light*Λ) bad)
    (n : Nested (Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z)
      (Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w) E (Dilation.back (SI.light*Λ) ⁻¹' B) U)
    (hu : u ∈ Ioc (0:ℝ) 1)
    (off : ∀ t ∈ I, ∀ᵐ x ∂volume, x ∉ collar v (SI.light*Λ) (SI.light*13) → J t x = 0)
    (s : Signed (U u) J (12 * (M * (SI.light*Λ)^2 * Y))) :
    Signed (U u) J (cost (core v.R v.z) M Y / (SI.light*Λ) * occupiedCount n u) := by
  have pd := mul_pos light_pos pl
  have pc := cost_nonneg (core v.R v.z) pm py
  have h := Ioc_subset_Icc_self hu
  let A := Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z
  refine ⟨s.trace,?_⟩
  intro j tr a ha b hb
  by_cases small : u * volume.real E ≤ volume.real A / 2
  · have sub := n.small u h small
    have zero (t : ℝ) (ht : t ∈ I) : ∀ᵐ x ∂volume.restrict (U u), J t x = 0 := by
      filter_upwards [ae_restrict_mem (n.reg _ h).op.measurableSet,
        ae_restrict_of_ae (off t ht)] with x m q
      exact q (fun i => disjoint_left.mp w.separated
        (collar_subset w (by norm_num : (13:ℝ) ≤ 23) i) (sub m))
    rw [tr.no_outflow (n.reg _ h) zero ha hb,abs_zero]
    exact mul_nonneg (div_nonneg pc pd.le) (occupied_pos n hu).le
  refine (s.bound j tr a ha b hb).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (occupied_large n hu (le_of_not_ge small)) (div_nonneg pc pd.le)))
  have base := n.inner
  rw [Dilation.volume_scale pd v.dom.oi.measurableSet] at base ⊢
  have pv : 0 < volume.real (core v.R v.z) := pos_of_mul_pos_right base (pow_pos pd _).le
  apply le_of_eq
  unfold cost
  field_simp

end Net

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
