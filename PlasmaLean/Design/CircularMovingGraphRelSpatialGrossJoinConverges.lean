/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinTests

/-! # True-velocity tests of complete measured histories -/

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
open scoped ContDiff ENNReal

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D : Set Space} {i : Fin 4} {y : SI.System W} {h : Space → ℝ}
variable {T : ℕ → Finset Space} {d : ℕ → ℝ} {g : ℕ → Space → Space → ℝ}
variable {a : ∀ j, ∀ v : T j, Segments D y i (g j v) v (d j)}
    {P : ∀ j, Measure (Route (T j))} {f : ∀ j, Sample → Route (T j)}

theorem Refinement.converges (r : Refinement h a P f) {F : Event × Space → ℝ}
    (m : Measurable F) {B : ℝ} (u : ∀ p, |F p| ≤ B)
    (c : ∀ z, Continuous (fun v => F (z,v))) :
    Tendsto (fun j => ∫ p, F p ∂velocities (P j) first last trace) atTop
      (𝓝 (∫ p, F p ∂measuredVelocities D y i h)) := by
  let := (r.laws 0).finite_phase
  have b (z : Event × Mark) (v : Space) : ‖F (z.1,v)‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact u _
  have k := r.tests (F:=fun z => F z.1) (m.comp measurable_fst).stronglyMeasurable
    (integrable_const B) b (ae_of_all _ (fun z => (c z.1).continuousAt))
  have e (j : ℕ) := ((r.laws j).histories.test m).1
  simp_rw [e]
  rw [measuredVelocities,integral_map actual_meas.aemeasurable m.aestronglyMeasurable]
  exact k

end Gross.Splice

namespace Device
open Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}




theorem Record.pinned_limit (rec : d.Record p o draw E₀ B₀ Z F r)
    {δ : ℕ → ℝ} (k : ∀ j, 0 < δ j) (b : Tendsto δ atTop (𝓝 0)) :
    ∃ S : ℕ → Finset Space, (∀ j, Cover (S j) (δ j)) ∧
      ∀ (i : Fin 4) (h : Space → ℝ), ContDiff ℝ ∞ h → (∀ q, 0 ≤ h q) →
        ∃ (a : ∀ j, ∀ v : S j, Segments p.E r.system i
            (Gross.Windows.weight (k j) i (S j) h v) v (δ j)) (P : ∀ j, Measure (Route (S j)))
            (f : ∀ j, Sample → Route (S j)),
          Refinement h a P f ∧
          Tendsto (fun j => pathAction (P j)) atTop (𝓝 (Gross.Windows.microscopic p.E r.system i h)) ∧
          Tendsto (fun j => ∫ z, Gross.Splice.error z^2 ∂comparison (a j) (P j)) atTop (𝓝 0) ∧
          ∀ F : Event × Space → ℝ, Measurable F → (∃ B, ∀ p, |F p| ≤ B) →
            (∀ z, Continuous (fun v => F (z,v))) →
            Tendsto (fun j => ∫ p, F p ∂velocities (P j) first last trace) atTop
              (𝓝 (∫ z, F z ∂measuredVelocities p.E r.system i h)) := by
  obtain ⟨S,c,w⟩ := rec.paired_limit k b
  refine ⟨S,c,?_⟩
  intro i h m n
  obtain ⟨a,P,q,z,v⟩ := w i h m n
  obtain ⟨f,u⟩ := refinement c b q
  refine ⟨a,P,f,u,z,v,?_⟩
  rintro F m ⟨B,j⟩ l
  exact u.converges m j l

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
