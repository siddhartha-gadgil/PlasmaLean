/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSix

/-! # Uniform control of the full signed conduction current -/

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

theorem current (E : Space) (ε : ℝ)
    (pm : 0 ≤ P.A+10*N) (pb : 0 ≤ B) (pv : 0 ≤ V₀) (pe : 0 ≤ E₀) (ps : 0 < δ) :
    ∃ F : Fin 6 → ℝ, (∀ i, 0 < F i) ∧ ∀ {Λ L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ},
      (∀ i, F i ≤ α i) →
      ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun j z => α j/z^3) d.W C Λ),
      Budget r V₀ E₀ →
      ∀ {a}, Probe a B → ∀ A : Space → Space,
      EqOn A (fun z => a z • E) (collar d.v Λ 13) →
      ∀ t ∈ Icc (0:ℝ) 10, |Conduction.current r A t| ≤ δ * Λ^2 := by
  let U := ∑ i, |charges (chargeUnit ε) i|
  have pu : 0 ≤ U := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let η := δ / (U+1)
  have p : 0 < η := by unfold η; positivity
  obtain ⟨D,pd,k⟩ := localize d pb
  choose F pf l using fun i => local_current d x y P P₀ R N Q i E ε pm pd pv pe p
  refine ⟨F,pf,?_⟩
  intro Λ L C s α f r j b q A e t ht
  obtain ⟨u,hu,su,g,sub⟩ := k j.size q
  have m : Conduction.current r A t = Conduction.current r (fun z => u z • E) t := by
    apply integral_congr_ae
    filter_upwards [r.local_current ht] with z h
    by_cases w : z ∈ collar d.v Λ 13
    · rw [e w,g w]
    simp [Conduction.density,h w]
  rw [m,current_eq r hu su E t]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have a : U * η ≤ δ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) p.le).trans
      (mul_div_cancel₀ _ (by positivity : U+1 ≠ 0)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a (sq_nonneg Λ))
  unfold U
  rw [mul_assoc,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (l i (f i) r j hu sub t ht) (abs_nonneg _)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
