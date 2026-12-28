/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCenterSI

/-! # A spatially constant observation ball can have a changed density -/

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


/-- Spatial constancy leaves the entire value, all angular and
velocity moments and their time dependence unspecified. -/
def Flat (u : ℝ → Space → Cell) (b : Space) :=
  ∀ t ∈ Retain.I, ∃ V : Cell, ∀ᵐ z ∂volume.restrict (ball b 1), u t z = V

theorem Flat.point (f : Flat u b) (j : b ∈ scaledInner v Λ)
    (d : b ∉ cthickening 13 (frontier (scaledInner v Λ))) (ht : t ∈ Retain.I)
    (p : 0 < δ)
    (m : (∫ w in ball (SI.light • b) SI.light, gap v Λ x y u t w) ≤
      δ * volume.real (ball (0:Space) (SI.light/4))) :
    ∀ᵐ z ∂volume.restrict (ball (SI.light • b) SI.light), gap v Λ x y u t z ≤ 3*(4*δ) := by
  have l := Spatial.light_pos
  obtain ⟨Z,h⟩ := f t ht
  let c := ‖Z-(inventory x).cell t‖
  let U := ball (SI.light • b) SI.light
  have a : QuasiMeasurePreserving (Dilation.back SI.light) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero l.ne')
  have eq : U = Dilation.back SI.light ⁻¹' ball b 1 := by
    rw [show U = _ from physical_ball _,Dilation.back,inv_smul_smul₀ l.ne']
  have z : ∀ᵐ z ∂volume.restrict U, gap v Λ x y u t z = c := by
    rw [eq]
    filter_upwards [ae_restrict_of_ae (a.ae ((ae_restrict_iff' measurableSet_ball).mp h)),
      ae_restrict_mem (measurableSet_ball.preimage
        (show Measurable (Dilation.back SI.light) by unfold Dilation.back; fun_prop))] with y he hy
    have w := (CompleteRun.same_side d _ (ball_subset_ball
      (by norm_num : (1:ℝ) ≤ 12) hy)).mpr j
    have i : y ∈ scaledInner v (SI.light*Λ) := by
      unfold scaledInner
      rw [← CompleteRun.scale_preimage]
      exact w
    rw [(gap_values y).1 i,show Operation.restore u t y = Z from he hy]
  have le : volume.real U * c ≤ δ * volume.real (ball (0:Space) (SI.light/4)) := by
    change (∫ w in U, gap v Λ x y u t w) ≤ _ at m
    rwa [integral_congr_ae z,setIntegral_const,smul_eq_mul] at m
  have s : volume.real (ball (0:Space) (SI.light/4)) ≤ volume.real U := by
    unfold U
    rw [Measure.addHaar_real_ball_center _ (SI.light • b)]
    exact measureReal_mono (ball_subset_ball (by linarith only [l])) measure_ball_lt_top.ne
  have v : 0 < volume.real U := by
    unfold U
    rw [Measure.addHaar_real_ball_center]
    exact center_volume l
  have t : c ≤ δ := by
    apply le_of_mul_le_mul_left _ v
    linarith only [le,mul_le_mul_of_nonneg_left s p.le]
  exact z.mono fun _ h => h.le.trans (t.trans (by linarith only [p]))

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
