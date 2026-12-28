/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Measure.Support
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallGap

/-! # No causal path to the wall from an actual emitted carrier -/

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

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse PhaseData Spatial Cuts

variable {ε C : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- A generous set of possible origins of pulse-induced wall loads, using
the six phase cells, reaction powers and the change of fields in the vessel.
The support of restricted volume ignores arbitrary values on null sets. -/
def MeteredRun.origins (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (t : ℝ) : Set Space :=
  (volume.restrict {z | Operation.restore r.cells t z ≠ 0 ∨
    r.input.powers.release t z ≠ 0 ∨ r.input.powers.alpha t z ≠ 0 ∨
    r.input.powers.rad t z ≠ 0 ∨ r.input.powers.sink t z ≠ 0 ∨
    Dilation.back (SI.light*Λ) z ∈ W ∧ (r.system.E t z ≠ 0 ∨
      r.system.B t z ≠ magneticUnit ε • v.field H (Dilation.back (SI.light*Λ) z))}).support

/-- The common closed carrier bound follows slice by slice without
assuming a pointwise representative of the evolved phase distribution. -/
theorem MeteredRun.origins_subset (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    r.origins t ⊆ wallSourceRegion v Λ := by
  have cl : IsClosed (wallSourceRegion v Λ) := isClosed_cthickening
  apply Measure.support_subset_of_isClosed cl
  rw [mem_ae_iff,Measure.restrict_apply cl.isOpen_compl.measurableSet,
    ← compl_compl ((wallSourceRegion v Λ)ᶜ ∩ _),← mem_ae_iff]
  filter_upwards [r.collar_cells ht,r.collar_fields wall pl ht] with z q h
  rintro ⟨off,a⟩
  obtain ⟨d,f,b,g,m⟩ := q off
  rcases a with u|u|u|u|u|⟨k,u|u⟩
  · exact u d
  · exact u f
  · exact u b
  · exact u g
  · exact u m
  · exact u (h off k).1
  exact u (h off k).2

/-- Necessary displacement and timing conditions for a carrier to reach
the wall. The condition permits scattering and delayed re-emission. -/
def MeteredRun.arrival (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (t : ℝ) : Prop :=
  ∃ u ∈ Icc (0:ℝ) t, ∃ z ∈ r.origins u, ∃ w ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' W),
    dist z w ≤ SI.light*(t-u)

/-- No such pulse-induced arrival exists during the ten-second test. -/
theorem MeteredRun.no_arrival (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pl : 0 < Λ) (sep : WallSeparated v W Λ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    ¬ r.arrival t := by
  rintro ⟨u,hu,z,hz,w,hw,d⟩
  have m : IsOpen (Dilation.back (SI.light*Λ) ⁻¹' W) :=
    wall.wall.op.preimage (by unfold Dilation.back; fun_prop)
  have b := r.origins_subset wall pl (Icc_subset_Icc_right ht.2 hu) hz
  rw [m.frontier_eq] at hw
  exact (sep z b w hw.2).not_ge
    (d.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ hu.1).trans ht.2) light_pos.le))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
