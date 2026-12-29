/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxExtent

/-! # Strong scattering damps the measured annular current uniformly in time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε : ℝ} (d : Device τ b)
    (x : Zone d.a c 1) (y : Zone d.a c 0.9) (P : Parameters)
    (P₀ R N Q : ℝ) {V₀ E₀ δ : ℝ}

/-- A single lower bound on one rate suffices uniformly over all other
rates, phase stops, sensors and choices of the unperturbed solution. -/
theorem annular (w : Window) (i : Fin 6) (E : Space) (ε : ℝ)
    (pm : 0 ≤ P.A+10*N) (pb : 0 ≤ B) (pv : 0 ≤ V₀) (pe : 0 ≤ E₀) (ps : 0 < δ) :
    ∃ F, 0 < F ∧ ∀ {Λ L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ},
      F ≤ α i →
      ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun j z => α j/z^3) d.W C Λ),
      Budget r V₀ E₀ →
      ∀ {a}, Probe a B → tsupport a ⊆ collar d.v Λ 23 →
      ∀ t ∈ Icc (0:ℝ) 10,
        |moment i a (w.component 0 (masses i) E) r.cells t| ≤ δ * Λ^2 := by
  obtain ⟨G,g⟩ := d.cap
  obtain ⟨J,pj,l⟩ := source_cap P (P.A+10*N) d.a.p pm
  choose D pd k using fun n => w.probe n E _ (masses_pos i)
  let cost (n : ℕ) :=
    residual (chargeUnit ε) G (P.A+10*N) B (D n) (2*w.R) V₀ E₀ J i
  have pc (n : ℕ) : 0 ≤ cost n := by
    have := pd n
    have := price_nonneg (chargeUnit ε) i g.pos
    unfold cost residual sourcePrice flowPrice
    positivity
  have p : 0 ≤ extent w E B (P.A+10*N) V₀ := by unfold extent; positivity
  obtain ⟨F,pf,bound⟩ := threshold w.ratio.1 w.ratio.2 p pc ps
  have := w.pa
  refine ⟨F*w.a^3/2,by positivity,?_⟩
  intro Λ L C s α f r j a q sub
  let h (n) := w.component n (masses i) E
  have ka := (collar_compact d.v j.size 23).of_isClosed_subset (isClosed_tsupport _) sub
  have ke : F ≤ w.strength (α i) := by
    rw [Window.strength,le_div_iff₀ (by positivity)]
    linarith only [f]
  apply bound (F:=fun n => moment i a (h n) r.cells)
    (D:=fun n => rateOf r i a (h n)) ke (sq_nonneg _)
  refine ⟨fun n => kinetic r j.pos i q.smooth ka (k n).smooth
    (w.component_compact n _ _),fun n => initial r i a (w.odd n _ E),
    fun n v _ => j.moment_le w n E q pb sub pm i v,?_⟩
  intro n
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact remainder w n E j (Ioc_subset_Icc_self ht) q pb (k n) (pd n) sub g pm pj l

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
