/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSimple

/-! # Local convergence of a flat sample supplies the charged work estimate -/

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

variable {Y : Pulse.Exterior.Profile} {Y' : ℝ → Cell} {Q₀ : MaxwellGroup.Fiber} {H₀ : Space}


theorem flat_cluster (cv : FlatRun.Converges r b z G Y Q₀ H₀ τ)
    (sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b
      (Sensors.radial _ pN F hi) P G z g)
    (lim : FrameLimit τ U₀ β (simple (Q₀,H₀) Y') (lift Y))
    (time : τ ∈ Ioo 0 S) (l : U₀ ≤ L) :
    sees r b τ U₀ β := by
  refine lim.cluster sample l time.2 strictMono_id _ _ ?_ (cv.phase _ (canvas_compact τ))
  let price := ‖Pulse.Transport.electric‖+‖Pulse.Transport.magnetic‖
  let diff (n : ℕ) (w : Spacetime) := ‖signal r b z n w - (Q₀,H₀)‖
  let X := Pulse.Discrepancy.window τ 0 (2*τ+6)
  have sub : screen τ ⊆ X := by
    intro w h
    exact ⟨h.1,closedBall_subset_ball (by linarith : 2*τ+5 < 2*τ+6) h.2⟩
  have lim' := (cv.field 0 (2*τ+6) (by linarith [time.1])).const_mul price
  rw [mul_zero] at lim'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim'
  · exact fun n => integral_nonneg fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  intro n
  change _ ≤ price * ∫ w in X, diff n w
  obtain ⟨K₀,c,m⟩ := window_compact τ 0 (2*τ+6)
  have cont : Continuous (signal r b z n) := observed_cont _
  have j : IntegrableOn (diff n) X :=
    (((cont.sub continuous_const).norm).continuousOn.integrableOn_compact c).mono_set m
  have j' := j.const_mul price
  rw [← integral_const_mul]
  have u : region₀ τ ≤ volume.restrict X := Measure.restrict_mono sub le_rfl
  refine le_trans ?_ (integral_mono_measure u
    (ae_of_all _ (fun _ => mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _))) j')
  refine integral_mono_ae (lim.field_int _ _ _) (j'.mono_measure u) ?_
  filter_upwards with w
  have f (D : Values →L[ℝ] Space) :
      ‖D (signal r b z n w) - D (Q₀,H₀)‖ ≤ ‖D‖ * diff n w := by
    rw [← map_sub]
    exact D.le_opNorm _
  dsimp only [price]
  rw [add_mul]
  exact add_le_add (f Pulse.Transport.electric) (f Pulse.Transport.magnetic)

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
