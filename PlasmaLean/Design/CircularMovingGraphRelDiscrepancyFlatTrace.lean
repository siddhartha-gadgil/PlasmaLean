/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFlatCases

/-! # Translated bulk convergence for homogeneous initial cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
namespace FlatRun
variable {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C : ℝ} {S : ℝ} {a₀ : Space} {R' T' : ℝ} {I O : Set Space} {y₀ : Space}

open Pulse.Discrepancy.Comparison Column.Change

variable {w : Space} {c₀ : Coordinates}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n)}
    {p₁' : Inventory x} {p₂' : Inventory y}


open Pulse.Discrepancy.Rays

open SheetRun Pulse.Discrepancy.Flat
variable {b : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : SpaceSlots}
    {Y : Pulse.Exterior.Profile} {Y' : ℝ → Cell} {H₀ : Space} {Q₀ : MaxwellGroup.Fiber}

variable (conv : Converges r b z F Y Q₀ H₀ τ)
include conv

theorem Converges.field_sq
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n)
    (sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b s P F z g)
    (short : τ < S) (J : Set Space) (cp : IsCompact J) :
    Tendsto (fun n => ∫ y in sectionSet τ J, ‖signal r b z n y - (Q₀,H₀)‖^2) atTop (𝓝 0) := by
  obtain ⟨d,j⟩ := cp.isBounded.subset_ball (0:Space)
  have sub : sectionSet τ J ⊆ window τ 0 |d| :=
    fun y hy => ⟨hy.1,ball_subset_ball (le_abs_self d) (j hy.2)⟩
  obtain ⟨D,dp,bound⟩ := StoppedRun.field_ceiling r bd wall pt ql sg large unit pd
  have t := (conv.field 0 |d| (abs_nonneg _)).mul_const (D + ‖(Q₀,H₀)‖)
  rw [zero_mul] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ t
  filter_upwards [sample.mono.tendsto_atTop.eventually bound,
    sample.mono.tendsto_atTop.eventually (sample.reach τ short)] with n h ht
  let f (x : Spacetime) := ‖signal r b z n x - (Q₀,H₀)‖
  have cf : Continuous f := by
    unfold f signal
    exact ((observed_cont n).sub continuous_const).norm
  obtain ⟨K,k,l⟩ := window_compact τ 0 |d|
  have int : IntegrableOn f (window τ 0 |d|) := (cf.continuousOn.integrableOn_compact k).mono_set l
  rw [← integral_mul_const]
  have int' := int.mul_const (D + ‖(Q₀,H₀)‖)
  refine le_trans (integral_mono_ae (((cf.pow 2).continuousOn.integrableOn_compact k).mono_set
    (sub.trans l)) (IntegrableOn.mono_set int' sub) ?_) (setIntegral_mono_set int'
      (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (by positivity)) (Eventually.of_forall sub))
  filter_upwards [ae_restrict_mem (section_meas τ cp.measurableSet)] with y hy
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add_left (h y.fst ⟨hy.1.1.le,hy.1.2.le.trans ht⟩ _) _)) (norm_nonneg _)

open Pulse.Discrepancy.Uniform Lateral
theorem Converges.trace (i : Fin 6) (c₀ : Coordinates)
    {J D : Set Space} {v₀ R₀ : ℝ}
    (mk : MeasurableSet J) (hv : v₀ < 1) (pv : 0 ≤ v₀) (pt : 0 ≤ τ)
    (hz : ∀ x ∈ J, |c₀.axial x|+τ ≤ R₀) (cp : IsCompact D)
    (sub : ∀ x ∈ J, closedBall x τ ⊆ D)
    (approx : Replacements c₀ J τ v₀ R₀ (fun n => Uniform.cost L
      (diff (fun n => (r n).time) F b z Y i n))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ᵐ q ∂volume.restrict (J ×ˢ Icc 0 τ), |discrepancy (Uniform.cost L
        (diff (fun n => (r n).time) F b z Y i n)) q| ≤ ε := by
  have bulk := conv.phase D cp i
  exact Uniform.trace c₀ mk hv pv pt hz sub bulk.meas bulk.int bulk.lim approx

end FlatRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
