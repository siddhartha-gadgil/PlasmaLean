/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedTraces

/-! # Identification of a radial comparison on strict prefixes -/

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
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}

variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T} {P' : ℝ}
    {b : Space} {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell} {A : ℝ}
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior
open Average (Spacetime)

namespace Solution
variable (d : Solution v pw pl e T p P P₀ R N Q L s rate f₀ T)

open CompleteRun Pulse.Discrepancy.Rays Pulse.Transport Rel.Kernel.Local.Reaction
theorem patch (lt : A < T) (r : ReferenceCell v.a s P A L Y V') (m : 0 ≤ M)
    (bd : ∀ t ∈ Icc 0 A, ∀ z, value Y t z ∈ Icc 0 M)
    {Z : ℕ → ℝ} (zero : Tendsto Z atTop (𝓝 0))
    (cost : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 A,
      phaseDistance 0 b 1 ((d.run n).f t) Y t ≤ Z n) :
    ∀ i, ∀ᵐ z ∂volume.restrict (Discrepancy.window A b 1),
      ∀ᵐ p ∂Average.ν L, d.g i z p = Y i (z.fst,p) := by
  let X := onPulse A Y
  have h := profile_box r m bd
  obtain ⟨ι,l,u,k⟩ := d.sample.discrepancy h
  intro i
  obtain ⟨mb,_,ge,wk⟩ := k i
  have ex : ∀ᵐ z ∂volume.restrict (Discrepancy.window A b 1), ∀ᵐ p, X i z p = Y i (z.fst,p) := by
    filter_upwards [ae_restrict_mem window_meas] with z hz
    exact ae_of_all _ fun v => ite_eq_left (Ioo_subset_Icc_self hz.1)
  have van : Function.uncurry (u i) =ᵐ[coneMeasure A b 1 L] 0 := by
    apply weak_zero lt.le wk mb.1 (fun x => mb.2 _ _) _ _
      (zero.comp (d.sample.mono.comp l).tendsto_atTop)
    · filter_upwards [(d.sample.mono.comp l).tendsto_atTop.eventually (cost.and (d.reach A lt))]
        with n hn
      have hit : A ≤ (d.run (d.z (ι n))).time := hn.2
      filter_upwards [sample_slice d.sample i (ι n) hit
        (fun t j => Sample.initial_square ((d.run _).pulse.evolution.box t
          (Icc_subset_Icc_right hit j))) r.mem r.agrees ex,
        ae_restrict_mem measurableSet_Ioo] with t a ht
      exact a.trans (hn.1 _ (Ioo_subset_Icc_self ht))
    · exact fun n => ((d.sample.observations.joint i (ι n)).sub (h i).1).norm
    intro n
    filter_upwards [d.sample.observations.box i (ι n)] with x hx
    rw [Real.norm_eq_abs,abs_abs,abs_le]
    have hy := (h i).2 x.1 x.2
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,le_abs_self s.v.M,le_abs_self M,
      abs_nonneg (stopBudget P T N)]
  have sub : coneMeasure A b 1 L ≤ Discrepancy.phase T L :=
    Measure.prod_mono (Measure.restrict_mono (show Discrepancy.window A b 1 ⊆ Pulse.slab T from fun _ h => Ioo_subset_Ioo_right lt.le h.1) le_rfl) le_rfl
  filter_upwards [Measure.ae_ae_of_ae_prod (van.and (ae_mono sub ge)),ae_restrict_mem window_meas]
    with z hz w
  filter_upwards [hz] with p hp
  have a := hp.2.trans_eq hp.1
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp a)).trans (ite_eq_left (Ioo_subset_Icc_self w.1))

theorem patch_cells (lt : A < T) (g : d.Traced u)
    (r : ReferenceCell v.a s P A L Y V') (m : 0 ≤ M)
    (bd : ∀ t ∈ Icc 0 A, ∀ z, value Y t z ∈ Icc 0 M)
    {Z : ℕ → ℝ} (zero : Tendsto Z atTop (𝓝 0))
    (cost : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 A,
      phaseDistance 0 b 1 ((d.run n).f t) Y t ≤ Z n) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 A), ∀ᵐ x ∂volume.restrict (ball b 1), u t x = V' t := by
  have j : ∀ᵐ z ∂volume.restrict (Discrepancy.window A b 1), cellsOf L d.g z = V' z.fst := by
    filter_upwards [ae_all_iff.mpr (d.patch lt r m bd zero cost),ae_restrict_mem window_meas] with z h s
    exact identify r (Ioo_subset_Icc_self s.1) h
  have j' := window_preserves.quasiMeasurePreserving.ae j
  filter_upwards [Measure.ae_ae_of_ae_prod j',
    ae_mono (Measure.restrict_mono ((Ioo_subset_Ioo_right lt.le).trans Ioo_subset_Ioc_self) le_rfl) g.slices] with t w z
  filter_upwards [w,ae_restrict_of_ae z] with x h k
  exact k.trans h


end Solution

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
