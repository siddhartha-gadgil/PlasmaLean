/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityUnitResolution

/-! # Physical and model balls with one common error estimate -/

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

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


def UnitEstimate (q : Survey v W B d D Λ) (x : Rel.Kernel.Zone a c 1)
    (y : Rel.Kernel.Zone a c 0.9) (u : ℝ → Space → Cell) (δ : ℝ) :=
  ∀ t ∈ Retain.I, ∀ z ∈ q.Z (resolutionCut Λ),
    (∫ w in ball z SI.light, gap v Λ x y u t w) ≤
      δ * volume.real (ball (0:Space) (SI.light/4))

theorem physical_ball (b : Space) :
    ball b SI.light = Dilation.back SI.light ⁻¹' ball (Dilation.back SI.light b) 1 := by
  have p := Spatial.light_pos
  ext z
  rw [mem_preimage,mem_ball,mem_ball,dist_eq_norm,dist_eq_norm,Dilation.back,Dilation.back,
    ← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_lt_iff₀ p,mul_one]

/-- The global profile constants are unnecessary away from the
current sheets. The same target works on all the packed balls. -/
theorem unit_estimate (L J : ℝ) (p : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ {tol Λ : ℝ} {x : Rel.Kernel.Zone a c 1}
      {y : Rel.Kernel.Zone a c 0.9} {q : Survey v W B d D Λ} {u : ℝ → Space → Cell},
      tol ∈ Icc (0:ℝ) σ → (∀ t ∈ Retain.I, StronglyMeasurable (u t)) →
      (∀ z ∈ q.Z (resolutionCut Λ), let b := Dilation.back SI.light z
        b ∈ scaledInner v Λ ∧ b ∉ cthickening 13 (frontier (scaledInner v Λ)) ∧
        ∀ t ∈ Retain.I, CellsClose u (inventory x).cell (ball b 1) t
          (Species.μ.real (allSlots L)*(6*(J*tol^2)))) →
      UnitEstimate q x y u δ := by
  let A := volume.real (ball (0:Space) (SI.light/4))
  let B₀ := volume.real (ball (0:Space) 1)
  let ξ := δ * A / (SI.light^3*B₀)
  have e := Spatial.light_pos
  have pa : 0 < A := center_volume (by positivity)
  have pb : 0 < B₀ := center_volume zero_lt_one
  have px : 0 < ξ := by unfold ξ; positivity
  obtain ⟨σ,i,k⟩ := unit_radius L J px
  refine ⟨σ,i,?_⟩
  intro tol Λ x y q u h m w t ht z hz
  let b := Dilation.back SI.light z
  obtain ⟨j,d,l⟩ := w z hz
  have a : Set.EqOn (gap v Λ x y u t)
      (fun v => ‖u t (Dilation.back SI.light v) - (inventory x).cell t‖) (ball z SI.light) := by
    intro v hv
    apply (gap_values v).1
    rw [physical_ball,mem_preimage] at hv
    unfold scaledInner
    rw [← CompleteRun.scale_preimage]
    exact (CompleteRun.same_side d _ (ball_subset_ball
      (by norm_num : (1:ℝ) ≤ 12) hv)).mpr j
  rw [setIntegral_congr_fun measurableSet_ball a,physical_ball]
  change (∫ v in Dilation.back SI.light ⁻¹' ball b 1,
    ‖u t (SI.light⁻¹ • v) - (inventory x).cell t‖) ≤ _
  rw [physical_integral measurableSet_ball (fun v => ‖u t v - (inventory x).cell t‖)]
  refine (mul_le_mul_of_nonneg_left (k h (m _ ht) (l _ ht)) (pow_pos e 3).le).trans_eq ?_
  change SI.light^3 * (ξ*B₀) = δ * A
  unfold ξ
  field_simp

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
