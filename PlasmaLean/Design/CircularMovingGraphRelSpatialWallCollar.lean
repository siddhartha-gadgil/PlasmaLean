/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallWave

/-! # An SI collar empty of all six species, local powers and wave energy -/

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

/-- Common closed upper support for material, reactions, and electromagnetic
disturbance over the ten seconds, measured in metres. -/
def wallSourceRegion (v : TraceVacuum l j A₀ B₀ D₀ E₀) (Λ : ℝ) :=
  cthickening (SI.light*13) (Dilation.back (SI.light*Λ) ⁻¹' closure (core v.S v.w))

/-- Every time slice is empty of charged particles and free neutrons in
the exterior collar. All four reported local powers vanish there too. -/
theorem MeteredRun.collar_cells (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume, z ∉ wallSourceRegion v Λ →
      Operation.restore r.cells t z = 0 ∧ r.input.powers.release t z = 0 ∧
      r.input.powers.alpha t z = 0 ∧ r.input.powers.rad t z = 0 ∧ r.input.powers.sink t z = 0 := by
  have m := r.clear.si.exterior t ht
  rw [CompleteRun.scale_preimage] at m
  filter_upwards [m] with z q e
  have b : Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w ⊆
      Dilation.back (SI.light*Λ) ⁻¹' closure (core v.S v.w) := preimage_mono subset_closure
  have j := q (fun h => e (cthickening_subset_of_subset _ b h))
  refine ⟨j,?_⟩
  simp [MeteredRun.input,Operation.input,Operation.powers,Operation.power,Operation.deposit,
    Operation.events,Operation.lossK,Operation.extracted,Operation.removed,Operation.radiation,
    Rel.Transfer.rawLoss,j,Operation.vacuum]

/-- Inside the vessel the physical fields on the collar equal the launch
fields. In particular the time-dependent electric power vanishes there. -/
theorem MeteredRun.collar_fields (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume, z ∉ wallSourceRegion v Λ → Dilation.back (SI.light*Λ) z ∈ W →
      r.system.E t z = 0 ∧ r.system.B t z =
        magneticUnit ε • v.field H (Dilation.back (SI.light*Λ) z) := by
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  filter_upwards [m.ae (r.run.exterior_wave wall pl ht),r.certified.fields t ht,
    r.certified.fields 0 (by constructor <;> norm_num),r.initial] with z w h j e off hz
  have d := h hz
  have g := j hz
  have b : Spatial.back z ∉ cthickening t (Dilation.back Λ ⁻¹' closure (core v.S v.w)) := by
    rw [wallSourceRegion,← CompleteRun.scale_preimage,Operation.closed_scale light_pos] at off
    exact fun u => off (cthickening_mono (ht.2.trans (by norm_num : (10:ℝ) ≤ 13)) _ u)
  dsimp only at d g
  rw [w b] at d
  rw [MaxwellGroup.initial] at g
  exact ⟨d.1.trans (g.1.symm.trans (e hz).1),d.2.trans (g.2.symm.trans (e hz).2)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
