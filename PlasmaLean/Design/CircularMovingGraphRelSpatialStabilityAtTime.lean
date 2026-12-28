/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityIdentify

/-! # Full phase error on the closed ten-second pulse -/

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

open Pulse.Every

theorem traces (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (p : 0 ≤ P.A+10*N) (c : Continuous H) (sg : Sample.Singular L rate) :
    ∃ u, Traced r u := by
  have a : Continuous (H ∘ Dilation.back Λ) := by unfold Dilation.back; fun_prop
  exact r.whole.every (by norm_num) p a.measurable
    ((a.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    masses_pos r.meas sg

/-- A full phase representative at every prescribed time, including
the terminal trace. No assertion of strong time continuity is needed. -/
def AtTime (u : ℝ → Space → Cell) (Y : Pulse.Exterior.Profile)
    (D : Set Space) (L B t : ℝ) : Prop :=
  ∃ f : Phase → ℝ, MemLp f 2 ν ∧
    (∀ᵐ x, ⇑(u t x) =ᵐ[Species.μ] fun y => f (x,y)) ∧
    (∫ z, (f z - homogeneous Y t z)^2 ∂slabMeasure D L) ≤ B

theorem Squared.every {D : Set Space} {B : ℝ} (est : Squared r Y D B)
    (ref : ReferenceCell a s P 10 L Y V') (md : MeasurableSet D) (fd : volume D ≠ ⊤)
    (p : 0 ≤ P.A+10*N) (c : Continuous H) (sg : Sample.Singular L rate)
    (tr : Traced r u) (t : ℝ) (ht : t ∈ Icc 0 10) : AtTime u Y D L (6*B) t := by
  have m := memLp_one_iff_integrable.mp (env_lp P p (Λ*R+10) L 1)
  have q := env_lp P p (Λ*R+10) L 2
  have a : Continuous (H ∘ Dilation.back Λ) := by unfold Dilation.back; fun_prop
  have cb : ∀ φ, Pulse.Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
      ContinuousOn (rhs r φ) (Icc 0 10) :=
    fun _ => Every.rhs r.whole pt p a.measurable
      ((a.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      masses_pos r.meas sg
  have ae : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∃ f,
      Every.Slice (envelope P (P.A+10*N) (Λ*R+10) L) (rhs r) t f ∧
      (∫ z, (f z - homogeneous Y t z)^2 ∂slabMeasure D L) ≤ 6*B := by
    filter_upwards [est.phase,ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
      (good r.whole p)] with s g hs
    obtain ⟨f,j,e⟩ := hs
    exact ⟨f,j,six ref fd (slice_lp q j) e g⟩
  obtain ⟨f,k,l⟩ := closed ref md fd m q cb ae ht
  exact ⟨f,slice_lp q k,identify tr ht m k,l⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
