/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompleteRun
public import PlasmaLean.Design.CircularMovingGraphRelEveryTrace

/-! # Agreement of the fixed winding limit with a local reference profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace CompleteRun

variable (d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol)

def onPulse (T : ℝ) (Y : Pulse.Exterior.Profile) (i : Fin 6)
    (x : Spacetime) (z : Space) : ℝ :=
  if x.fst ∈ Icc 0 T then Y i (x.fst,z) else 0

theorem profile_box (r : ReferenceCell a s P T L Y V') (m : 0 ≤ M)
    (bd : ∀ t ∈ Icc 0 T, ∀ z, value Y t z ∈ Icc 0 M) :
    ∀ i, LimitBox M (onPulse T Y i) := by
  intro i
  refine ⟨?_,fun x z => ?_⟩
  · have f : Continuous (fun z : Spacetime × Space => z.1.fst) := by fun_prop
    exact Measurable.ite (measurableSet_Icc.preimage f.measurable)
      ((r.smooth i).continuous.measurable.comp (f.prodMk continuous_snd).measurable)
      measurable_const
  unfold onPulse
  split
  · exact bd _ ‹_› (i,z)
  exact ⟨le_rfl,m⟩

theorem patch (r : ReferenceCell a s P T L Y V') (m : 0 ≤ M)
    (bd : ∀ t ∈ Icc 0 T, ∀ z, value Y t z ∈ Icc 0 M)
    {Z : ℕ → ℝ} (zero : Tendsto Z atTop (𝓝 0))
    (cost : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      phaseDistance 0 b 1 ((d.run n).f t) Y t ≤ Z n) :
    ∀ i, ∀ᵐ z ∂volume.restrict (Discrepancy.window T b 1),
      ∀ᵐ p ∂Average.ν L, d.g i z p = Y i (z.fst,p) := by
  let X := onPulse T Y
  have h := profile_box r m bd
  obtain ⟨ι,l,u,k⟩ := d.sample.discrepancy h
  intro i
  obtain ⟨mb,_,ge,wk⟩ := k i
  have ex : ∀ᵐ z ∂volume.restrict (Discrepancy.window T b 1), ∀ᵐ p, X i z p = Y i (z.fst,p) := by
    filter_upwards [ae_restrict_mem window_meas] with z hz
    exact ae_of_all _ fun v => ite_eq_left (Ioo_subset_Icc_self hz.1)
  have van : Function.uncurry (u i) =ᵐ[coneMeasure T b 1 L] 0 := by
    apply weak_zero le_rfl wk mb.1 (fun x => mb.2 _ _) _ _
      (zero.comp (d.sample.mono.comp l).tendsto_atTop)
    · filter_upwards [(d.sample.mono.comp l).tendsto_atTop.eventually (cost.and d.full)]
        with n hn
      have hit : T ≤ (d.run (d.z (ι n))).time := hn.2.ge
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
  have sub : coneMeasure T b 1 L ≤ Discrepancy.phase T L :=
    Measure.prod_mono (Measure.restrict_mono (show Discrepancy.window T b 1 ⊆ Pulse.slab T from fun _ h => h.1) le_rfl) le_rfl
  filter_upwards [Measure.ae_ae_of_ae_prod (van.and (ae_mono sub ge)),ae_restrict_mem window_meas]
    with z hz w
  filter_upwards [hz] with p hp
  have a := hp.2.trans_eq hp.1
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp a)).trans (ite_eq_left (Ioo_subset_Icc_self w.1))

end CompleteRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
