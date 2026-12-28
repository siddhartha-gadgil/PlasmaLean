/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPhaseCap
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityIntegral

/-! # Finite-cover estimate for a whole pressure region -/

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


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

/-- Both integrals are over a full pressure region, including its
side of each interface. Only the phase requires an exceptional set
of times. The integrability conclusion rules out a vacuous estimate. -/
structure Squared (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (Y : Pulse.Exterior.Profile) (D : Set Space) (B : ℝ) : Prop where
  field : ∀ t ∈ Icc (0:ℝ) 10,
    (∫ z in D, ‖(Stability.field r t - (r.run 0).u₀) z‖^2) ≤ B
  phase : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ i : Fin 6,
    IntegrableOn (phase_error r Y i t) D ∧ (∫ z in D, phase_error r Y i t z) ≤ B

theorem Squared.mono {D : Set Space} {A B : ℝ}
    (h : Squared r Y D A) (ab : A ≤ B) : Squared r Y D B :=
  ⟨fun _ ht => (h.field _ ht).trans ab,
    h.phase.mono fun _ k i => ⟨(k i).1,(k i).2.trans ab⟩⟩

theorem bounded_integral {D : Set Space} {f : Space → ℝ} {M : ℝ}
    (fd : volume D ≠ ⊤) (mf : Measurable f) (pf : ∀ z, 0 ≤ f z) (cap : ∀ z, f z ≤ M) :
    IntegrableOn f D ∧ (∫ z in D, f z) ≤ volume.real D * M := by
  have a : IntegrableOn (fun _ => M) D := integrableOn_const fd
  have i : IntegrableOn f D := by
    refine a.mono' mf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (pf z)]
    exact cap z
  refine ⟨i,(integral_mono_ae i a (ae_of_all _ cap)).trans ?_⟩
  rw [setIntegral_const,smul_eq_mul]

theorem summed {D E V : Set Space} {F G : Finset Space} {A B M : ℝ}
    (h : Cover D E F) (c : Cover V (V \ E) G)
    (md : MeasurableSet D) (fd : volume D ≠ ⊤) (me : MeasurableSet E) (ve : E ⊆ V)
    (pa : 0 ≤ A) (pb : 0 ≤ B)
    (bulk : ∀ b ∈ F, Bounded r Y b 1 A)
    (field_cap : ∀ b t, t ∈ Icc (0:ℝ) 10 → ‖localization b 1 (field r t - (r.run 0).u₀)‖^2 ≤ B)
    (phase_cap : ∀ i t, Measurable (phase_error r Y i t) ∧ ∀ z, phase_error r Y i t z ≤ M)
    (vol : volume.real (ball (0:Space) 1) * M ≤ B) :
    Squared r Y D (packing D * A + packing V * B) := by
  constructor
  · intro t ht
    let u := field r t - (r.run 0).u₀
    have i : Integrable (fun z => ‖u z‖^2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
    apply h.whole c md me ve (fun z => sq_nonneg _) pa pb i.integrableOn
    · intro b hb
      exact ⟨i.integrableOn,(local_norm b 1 u).symm.le.trans ((bulk b hb).field t ht)⟩
    exact fun b _ => ⟨i.integrableOn,(local_norm b 1 u).symm.le.trans (field_cap b t ht)⟩
  have a : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ b ∈ (F : Set Space), ∀ i,
      (∫ z in ball b 1, phase_error r Y i t z) ≤ A :=
    (ae_ball_iff F.countable_toSet).mpr fun b hb => (bulk b hb).phase
  filter_upwards [a] with t ht i
  have g := phase_cap i t
  have k {D : Set Space} (p : volume D ≠ ⊤) :=
    bounded_integral p g.1 (phase_error_nonneg i t) g.2
  refine ⟨(k fd).1,h.whole c md me ve (phase_error_nonneg i t) pa pb (k fd).1
    (fun b hb => ⟨(k measure_ball_lt_top.ne).1,ht b hb i⟩) ?_⟩
  intro b _
  refine ⟨(k measure_ball_lt_top.ne).1,(k measure_ball_lt_top.ne).2.trans ?_⟩
  rw [Measure.addHaar_real_ball_center]
  exact vol

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
