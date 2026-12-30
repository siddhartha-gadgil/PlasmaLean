/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOccupationInverse

/-! # Real-valued protected occupation and its momentum moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic
namespace Occupation
variable {D : Set Space} {i : Fin 4} {G : Space → ℝ≥0∞} {g : Space → ℝ}

def display (A : Set Space) (g : Space → ℝ) (s : Gross.Tree.Kinetic.State) :=
  A.indicator (fun _ => g s.2.2) s.2.1

theorem display_meas (m : MeasurableSet A) (f : Measurable g) : Measurable (display A g) :=
  (f.comp measurable_snd.snd).indicator (m.preimage measurable_snd.fst)

theorem display_nonneg (A : Set Space) (n : ∀ p, 0 ≤ g p) (s : Gross.Tree.Kinetic.State) :
    0 ≤ display A g s := indicator_nonneg (fun _ _ => n _) _

theorem display_read (A : Set Space) (g : Space → ℝ) :
    (fun s => ENNReal.ofReal (display A g s)) = read A (ofReal g) := by
  funext s
  by_cases k : s.2.1 ∈ A <;> simp [k,display,read,ofReal]

def amount {k : Preparation} {c : ℝ} (x : Zone k c 1) (i : Fin 4) (n : ℕ) :=
  (moment x i (ofReal (power n))).toReal

theorem amount_nonneg {k : Preparation} {c : ℝ} (x : Zone k c 1) (i : Fin 4) (n : ℕ) :
    0 ≤ amount x i n := ENNReal.toReal_nonneg

variable (r : Measurement d) (h : d.Preserved y r.cells)
include h

theorem integrable (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : A ⊆ protectedSI v W w Λ) (i : Fin 4) (f : Measurable g) (n : ∀ p, 0 ≤ g p)
    (z : moment x i (ofReal g) < ⊤) :
    Integrable (display A g) (occupied D r.system i 0 10) := by
  refine ⟨(display_meas m f).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (display_nonneg A n))).mpr ?_⟩
  rw [display_read,on_protected r h reg m q i (G:=ofReal g) f.ennreal_ofReal]
  exact ENNReal.mul_lt_top (lt_of_le_of_lt (measure_mono inter_subset_right)
    reg.bd.measure_lt_top) z

theorem integral_eq (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : A ⊆ protectedSI v W w Λ) (i : Fin 4) (f : Measurable g) (n : ∀ p, 0 ≤ g p)
    (z : moment x i (ofReal g) < ⊤) :
    (∫ s, display A g s ∂occupied D r.system i 0 10) =
      volume.real (A ∩ D) * (moment x i (ofReal g)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (display_nonneg A n))
    (integrable r h reg m q i f n z).aestronglyMeasurable,display_read,
    on_protected r h reg m q i (G:=ofReal g) f.ennreal_ofReal,ENNReal.toReal_mul,measureReal_def]

theorem integrable_power (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : A ⊆ protectedSI v W w Λ) (i : Fin 4) {n : ℕ} (pn : n < 3) :
    Integrable (display A (power n)) (occupied D r.system i 0 10) :=
  integrable r h reg m q i (measurable _) (nonneg _) (finite_power x i pn)

theorem integral_power (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : A ⊆ protectedSI v W w Λ) (i : Fin 4) {n : ℕ} (pn : n < 3) :
    (∫ s, display A (power n) s ∂occupied D r.system i 0 10) =
      volume.real (A ∩ D) * amount x i n :=
  integral_eq r h reg m q i (measurable _) (nonneg _) (finite_power x i pn)

end Occupation

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
