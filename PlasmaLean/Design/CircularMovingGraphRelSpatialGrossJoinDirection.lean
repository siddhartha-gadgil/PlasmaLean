/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinNearby

/-! # All nearby displacements follow the marked microscopic direction at a prescribed instant -/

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

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {p : ℝ × Route S} {n : ℕ}

theorem Complete.sector (q : Complete h a P) (t : ℝ) :
    ∀ᵐ z ∂snapshot a P t,
      ‖transportVelocity z.2 - (label (t,z.1) : Space)‖ ≤ δ := by
  let := q.finite_live t
  have m : Measurable (fun z : Route S × Mark => (label (t,z.1) : Space)) :=
    measurable_subtypeVal.comp (label_meas.comp (measurable_const.prodMk measurable_fst))
  apply (Measure.ae_compProd_iff (measurableSet_le
    ((measurable_transportVelocity.comp measurable_snd).sub m).norm measurable_const)).mpr
  apply ae_of_all
  intro H
  let v := label (t,H)
  exact (q.resolution.partition.around v v.property).sector y
    (q.resolution.partition.smooth v v.property) (t,trace H t)

theorem Valid.velocity_interval (q : Valid D y i δ g H)
    {m : Mark} (u : ‖transportVelocity m - (entry H n).1‖ ≤ δ)
    {s r : ℝ} (k : Active H s n) (b : Active H r n) (e : s ≤ r) :
    ‖(trace H r - trace H s) - (r-s) • transportVelocity m‖ ≤ 2*δ*(r-s) := by
  let v : Space := (entry H n).1
  have z : ‖(r-s) • v - (r-s) • transportVelocity m‖ ≤ δ*(r-s) := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr e),
      norm_sub_rev,mul_comm]
    exact mul_le_mul_of_nonneg_right u (sub_nonneg.mpr e)
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((r-s) • v) _).trans
    ((add_le_add (q.displacement k b e) z).trans_eq (by ring))

/-- Every sufficiently short displacement near the marked instant, on
the time domain of the pulse, has a velocity error bounded by twice
the window radius. -/
structure LocalMotion (D : Set Space) (δ t : ℝ) (H : Route S) (m : Mark) : Prop where
  history : Trajectory D (first H) (last H) (trace H)
  strict : first H < last H
  present : t ∈ Icc (first H) (last H)
  neighborhood : ∃ U ∈ 𝓝[I] t, U ⊆ Icc (first H) (last H) ∧
    ∀ s ∈ U, ∀ r ∈ U, s ≤ r →
      ‖(trace H r - trace H s) - (r-s) • transportVelocity m‖ ≤ 2*δ*(r-s)

theorem Complete.localMotion (q : Complete h a P) (k : t ∈ I) :
    ∀ᵐ z ∂snapshot a P t, LocalMotion D δ t z.1 z.2 := by
  have j : ∀ᵐ H ∂liveAt P t, Valid D y i δ g H ∧ RegularAt H t ∧
      t ∈ Icc (first H) (last H) := by
    have u : MeasurableSet (present (first (S:=S)) last t) :=
      (measurableSet_le first_meas measurable_const).inter
        (measurableSet_le measurable_const last_meas)
    filter_upwards [ae_restrict_mem u,ae_restrict_of_ae q.causal,
      ae_restrict_of_ae (q.regularAt t)] with H w v b
    exact ⟨v.1,b,w⟩
  rw [← q.snapshot_fst k,Measure.fst] at j
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable j,q.sector t] with z w u
  obtain ⟨m,l⟩ := w.1.select w.2.2
  rw [label,w.1.index_eq w.2.1.free l] at u
  exact ⟨w.1.trajectory,w.1.live,w.2.2,{r | Active z.1 r m},w.1.nearby w.2.1 l,
    fun _ b => w.1.when_active b,fun _ b _ k => w.1.velocity_interval u b k⟩

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
