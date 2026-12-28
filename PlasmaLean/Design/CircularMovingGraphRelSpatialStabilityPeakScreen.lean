/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakWallJump

/-! # Centered planar references supply a bounded local comparison frame -/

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

variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C S : ℝ} {I O : Set Space} {y₀ w : Space} {c₀ : Coordinates}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : SpaceSlots} {α : Fin 6 → ℝ}

variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}


namespace Stability.Peak

open SheetRun Pulse.Retarded.Timelike

variable {U₀ Y₀ : ℝ} {d : Space}


def fieldPrice (e M P' U₀ : ℝ) (P : Parameters) :=
  |U₀ + drivenEnvelope e M P' U₀ 10 P|

theorem step_field (u : Realization τ e M P' D Z L a.p P rate B l₀ r₀)
    (f : Column.Fits l₀ M P') (j : Column.Fits r₀ M P')
    (off : ∀ x, ‖B x - d‖ ≤ U₀) (length : τ ≤ 10)
    (t : ℝ) (ht : t ∈ Icc 0 τ) (z : ℝ) :
    ‖signalE u (t,z)‖ ≤ fieldPrice e M P' U₀ P := by
  have i : Line.Incident (fun x => B x-d) U₀ := ⟨u.incident.1.sub measurable_const,off⟩
  have m := (Kinetic.incident_bound i (t,z)).1
  rw [Kinetic.offset_electric] at m
  have b := u.offset_driven f j off _ ht z
  rw [Prod.norm_def] at b
  have k : drivenEnvelope e M P' U₀ τ P ≤ drivenEnvelope e M P' U₀ 10 P := by
    have h := P.nonneg.2.2.2
    have h' := launchEnvelope_nonneg M P'
    have pt := u.pt.le
    unfold drivenEnvelope Kinetic.ceiling
    gcongr
  exact (norm_add_le _ _).trans ((add_le_add m ((max_le_iff.mp b).1.trans k)).trans
    (le_abs_self _))

def sheetFrame (c₀ : Coordinates) (u : Realization τ e M P' D Z L a.p P rate B l₀ r₀)
    (z : Spacetime) : Frame :=
  (c₀.vector (signalE u) (z.fst,z.snd),c₀.vector (signalB u) (z.fst,z.snd),
    cellsOf L (c₀.phase u) z)

theorem sheet_int (c₀ : Coordinates) (u : Realization τ e M P' D Z L a.p P rate B l₀ r₀) :
    Integrable (sheetFrame c₀ u) (region₀ τ) := by
  have a : Continuous (fun x : Spacetime => (x.fst,c₀.axial x.snd)) := by
    unfold Coordinates.axial
    fun_prop
  have m : AEStronglyMeasurable (sheetFrame c₀ u) (region₀ τ) :=
    ((c₀.O.symm.continuous.measurable.comp ((signal_meas u).1.comp
      a.measurable)).aestronglyMeasurable).prodMk
      (((c₀.O.symm.continuous.measurable.comp ((signal_meas u).2.comp
        a.measurable)).aestronglyMeasurable).prodMk (c₀.phase_meas u _))
  apply Integrable.of_bound m (max (D+drivenEnvelope e M P' D τ P) (countCeiling L u.C))
  have sub : screen τ ⊆ Pulse.slab τ := fun _ h => h.1
  filter_upwards [ae_restrict_mem (screen_meas τ),ae_restrict_of_ae_restrict_of_subset sub
    (c₀.packed_ae u)] with z hz g
  have b := signal_bound u _ (Ioo_subset_Icc_self hz.1) (c₀.axial z.snd)
  simp only [sheetFrame,Prod.norm_def,Coordinates.vector,LinearIsometryEquiv.norm_map]
  refine max_le (b.1.trans (le_max_left ..))
    (max_le (b.2.trans (le_max_left ..)) (le_trans ?_ (le_max_right ..)))
  rw [L1.norm_eq_integral_norm]
  exact count_bound g.box g.support

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
