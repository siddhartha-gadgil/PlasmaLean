/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUncutLogged

/-! # Simultaneous gain and survey records for every uncut instrument -/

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


namespace Stability.Peak

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}


open PhaseData


variable {C₀ : ℝ} {α : Fin 6 → ℝ}

open Cuts

/-- A posteriori guarantees for every actual measurement, with a
single launch tolerance for the entire family of sensors, admissible
surveys and plants. The angular law here is fixed before the tolerance. -/
def Surveyed (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) (P : Parameters) (P₀ N Q L : ℝ) (rate : Fin 6 → ℝ → ℝ) (W : Set Space)
    (B : Set Space) (d D θ C : ℝ) (ha : a.Sharp) :=
  ∀ η > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
    ∀ {R amp : ℝ}, amp ∈ Icc (0:ℝ) σ →
    ∀ {s : Sensors} (z : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ amp),
      SurveyLog z B d D θ ha ∧
      (∀ t ∈ Icc (0:ℝ) 10, |released v Λ a.p P z.cells t - target v x y t| < η) ∧
      Yield v Λ amp a.p P z.cells ∧ Absorbed Λ z.cells (released v Λ a.p P z.cells 10)

theorem Preset.uncut_surveys (j : Preset x y P P₀ N Q)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (bd : LaunchCap.Bounds v H C₀) (ch : Continuous H) (inner : (core v.R v.z).Nonempty)
    (ha : a.Sharp) (ql : Q < L) (ε : ℝ) (h : ∀ i, Measurable (rate i))
    (sg : Sample.Singular L rate) {B : Set Space} {d θ : ℝ} (fit : Fits v θ)
    (m : Regular B) (inside : closure B ⊆ core v.R v.z) (pd : 0 < d) (D C : ℝ) :
    Surveyed v H x y ε P P₀ N Q L rate W B d D θ C ha := by
  let F := max L (Rel.Collision.A+7000)
  have fl : L ≤ F := le_max_left ..
  have hi : Rel.Collision.A+7000 ≤ F := le_max_right ..
  obtain ⟨src⟩ := j.sources (Spatial.chargeUnit ε) F hi j.radial
  obtain ⟨K,M,Z,_,_,_,accurate⟩ := j.uncut_accuracy wall bd ch inner (Spatial.chargeUnit ε) ql
  obtain ⟨d₁,p₁,log⟩ := survey_log ha inner bd wall ch (j.settings ql fl hi) j.shared
    ql.le h sg j.hn j.radial le_rfl fit m inside pd D ε C K M
  intro η pe
  obtain ⟨d₂,p₂,acc⟩ := accurate η pe
  refine ⟨min d₁ d₂,⟨lt_min p₁ p₂.1,(min_le_right ..).trans p₂.2⟩,?_⟩
  filter_upwards [acc,log] with Λ good logs R amp small s r
  obtain ⟨z⟩ := r.run.restore src (by norm_num) ql j.hQ fl
  let b := z.measured fl
  obtain ⟨est,err,pe,y,gain⟩ := good (Icc_subset_Icc_right (min_le_right ..) small) sg
    b.run b.cells b.traces
  exact ⟨z.log fl (logs (Icc_subset_Icc_right (min_le_left ..) small) b est gain),
    fun t ht => (err t ht).trans_lt pe,y,gain⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
