/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelUnifiedInstruments

/-! # Reconstructing all survey records from a measured trajectory -/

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


/-- The observer may choose a survey and supply an admissible plant
after seeing this particular current-carrying pulse. -/
def SurveyLog {C : ℝ} (z : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (B : Set Space) (d D θ : ℝ) (ha : a.Sharp) : Prop :=
  ∀ q : Survey v W B d D Λ, ∀ p : Burn.Operating.Plant, p.Safe →
    ∃ l, Logged q z.system a.p P z.cells ε tol p l ∧ Budgeted q θ z.run ha l ∧
      Successful q x y ha l

variable {θ C₀ : ℝ}

/-- This assertion applies to every measured realization satisfying
the phase error and yield estimates. No particular choice of the
representative on the magnetic surfaces is involved. -/
theorem survey_log (ha : a.Sharp)
    (inner : (core v.R v.z).Nonempty) (bd : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (cfg : Settings s P P.A P₀ L c)
    (shared : Mild.Column.Shared x y P.A P₀) (ql : Q ≤ L)
    (h : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate)
    (hn : 0 ≤ N) (pm : 0 ≤ P.A+10*N) (size : P.A+10*N ≤ s.v.M)
    (fit : Fits v θ) (m : Regular B) (inside : closure B ⊆ core v.R v.z)
    (pd : 0 < d) (D ε C K₁ M₁ : ℝ) :
    ∃ σ > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ {R tol : ℝ},
      tol ∈ Icc (0:ℝ) σ → ∀ z : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol,
      Both z.run z.cells (K₁*Λ^3*tol^2+M₁*Λ^2) →
      Absorbed Λ z.cells (released v Λ a.p P z.cells 10) →
      SurveyLog z B d D θ ha := by
  obtain ⟨δ,pδ,b⟩ := budget inner s a P fit.1.1
  obtain ⟨σ,pσ,hσ⟩ := small_radius inner x y L K₁ M₁ pδ
  obtain ⟨γ,hγ⟩ := allowance C
  obtain ⟨σ',pσ',hσ'⟩ := any_latitude (W:=W) bd wall ch cfg shared ql h sg hn
    (Spatial.chargeUnit ε) C D inner inside pd
  obtain ⟨σ₃,pσ₃,hσ₃⟩ := center_control bd wall ch cfg shared ql h sg hn
    (Spatial.chargeUnit ε) hγ.pos
  have scale : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  refine ⟨_,lt_min (lt_min pσ pσ') (lt_min pσ₃ (by norm_num : (0:ℝ) < 0.001)),?_⟩
  filter_upwards [hσ,hσ',eventually_gt_atTop 0,scale.eventually (eventually_ge_atTop 1),
    clear_buffer m inside,fits_resolution inner,hσ₃]
    with Λ bound verified pl p clear fits center R tol lt z est gain q plant safe
  have l := lt.2
  simp only [le_min_iff] at l
  have j := instruments_of_metered z
  obtain ⟨l',record⟩ := j.log q pl pm z.traces gain (l.2.2.trans (by norm_num)) safe
  have small := est.small z.traces pl q (bound tol ⟨lt.1,l.1.1⟩)
  have ok := small.budgeted b cfg shared size pm z.traces record.toObserved
    j.thermal ha wall ch sg pl p fit clear
  refine ⟨l',record,ok,?_⟩
  have loc (w : Space) (hw : w ∈ q.Z (resolutionCut Λ)) :
      Dilation.back SI.light w ∈ Dilation.back Λ ⁻¹' B := by
    rw [← mem_preimage,CompleteRun.scale_preimage]
    exact q.buffer p fits hw
  have sm := est.small z.traces pl q le_rfl
  obtain ⟨_,v⟩ := verified z.run z.traces ⟨lt.1,l.1.2⟩ (q:=q)
    (fun t ht => (sm t ht).1)
  refine (Refines.refl q).performance v hγ ?_ sm j.thermal ha j.uniform.count
    (l.2.2.trans (by norm_num)) record.toObserved ok.powers
  intro t ht w hw
  obtain ⟨hit,i,o⟩ := clear _ (loc w hw)
  simpa only [Dilation.back,smul_inv_smul₀ Spatial.light_pos.ne'] using
    center z.run z.traces pl ⟨lt.1,l.2.1⟩ hit i o t ht

end Stability


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
