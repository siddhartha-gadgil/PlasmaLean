/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCenter

/-! # Planar amplitude bounds from a magnetic jump -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open scoped ENNReal
open Transfer
namespace Kinetic

variable {T e L C A D : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {W : ℝ → Space} {u₀ : ℝ → Cell} {g : Fin 6 → ℝ × ℝ → Space → ℝ}
    {φ a b : ℝ → ℝ → ℝ}


variable {t : ℝ}

/-- Only the oscillation of the incident profile enters the electric
bound. The magnetic estimate measures departure from the chosen offset. -/
theorem offset_fields
    (w : ∀ t ∈ Icc 0 T, Tested t e L d P ν (Line.electric W (current e L g))
      (Line.magnetic W (current e L g)) u₀ g)
    (b₀ : Space) (q : Bounds T C L P u₀ g) (i : Line.Incident (fun x => W x - b₀) D)
    (u : ∀ᵐ x, integralTest weight (u₀ x) ≤ A) (p : 0 ≤ A)
    (n : ∀ᵐ x, integralTest (chargeTest e) (u₀ x) = 0)
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ x, ‖Line.electric W (current e L g) (t,x)‖ ≤ D + ceiling e (A+D^2/2) (3899*P.rate) T ∧
      ‖Line.magnetic W (current e L g) (t,x) - Line.transverse b₀‖ ≤ D + ceiling e (A+D^2/2) (3899*P.rate) T := by
  have m : ceiling e (A+D^2/2) (3899*P.rate) t ≤ ceiling e (A+D^2/2) (3899*P.rate) T := by
    have r := P.nonneg.2.2.2
    have v := ht.1
    have l := ht.2
    unfold ceiling
    gcongr
  filter_upwards [(w t ht).offset_driven b₀ (q.prefix ht.2) ht.1 i u n] with x k
  have d := incident_bound i (t,x)
  rw [← offset_electric W b₀,← offset_magnetic W b₀,
    (Line.split (fun x => W x - b₀) (current e L g) (t,x)).1,
    (Line.split (fun x => W x - b₀) (current e L g) (t,x)).2]
  exact ⟨(norm_add_le _ _).trans (add_le_add d.1 (k.1.trans m)),
    (norm_add_le _ _).trans (add_le_add d.2 (k.2.trans m))⟩


/-- A step has radius exactly half its jump about the midpoint. -/
theorem half_jump (X Y : Space) (W : ℝ → Space) (h : Measurable W)
    (s : ∀ x, W x = X ∨ W x = Y) :
    Line.Incident (fun x => W x - (2:ℝ)⁻¹ • (X+Y)) (‖X-Y‖/2) := by
  refine ⟨h.sub measurable_const,fun x => ?_⟩
  change ‖W x - (2:ℝ)⁻¹ • (X+Y)‖ ≤ _
  rcases s x with i|i
  · rw [i,show X - (2:ℝ)⁻¹ • (X+Y) = (2:ℝ)⁻¹ • (X-Y) by module,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    linarith
  rw [i,show Y - (2:ℝ)⁻¹ • (X+Y) = (2:ℝ)⁻¹ • (Y-X) by module,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹),norm_sub_rev]
  linarith

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
