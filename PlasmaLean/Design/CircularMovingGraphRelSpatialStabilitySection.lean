/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMetered

/-! # Integrated phase discrepancy under the SI coordinate scaling -/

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

open Cuts PhaseData Contract Rel.Transfer PhotonCost
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {r' : CompleteRun v H x y (Spatial.chargeUnit ε) 10 pt P P₀ R N Q L s rate Λ tol}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}

/-- Absolute discrepancy on a model region, expressed per spatial
point in physical coordinates and extended by zero. -/
def sectionGap (u : ℝ → Space → Cell) (f : ℝ → Cell) (D : Set Space) (t : ℝ) (z : Space) :=
  (D.indicator fun x => ‖u t x - f t‖) (SI.light⁻¹ • z)

theorem CellsClose.section_bound {t K₀ M₀ V : ℝ} {D : Set Space}
    (j : CellsClose u V' D t
      (Species.μ.real (allSlots L)*(6*(K₀*Λ^3*tol^2+M₀*Λ^2))))
    (m : StronglyMeasurable (u t)) (md : MeasurableSet D) (fd : volume D ≠ ⊤)
    (pl : 0 < Λ) (vol : volume.real D = Λ^3*V) :
    Integrable (sectionGap u V' D t) ∧
    (∫ z, sectionGap u V' D t z) ≤
      (SI.light*Λ)^3 * Real.sqrt (V*((Species.μ.real (allSlots L)*6)*(K₀*tol^2+M₀*Λ⁻¹))) := by
  let f := fun z => ‖u t z - V' t‖
  have k : Error D (Species.μ.real (allSlots L)*(6*(K₀*Λ^3*tol^2+M₀*Λ^2))) f :=
    ⟨(memLp_two_iff_integrable_sq
       (m.sub stronglyMeasurable_const).norm.aestronglyMeasurable).mpr j.1,j.2⟩
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using fd.lt_top⟩
  have i : Integrable (D.indicator f) := (integrable_indicator_iff md).mpr
    (k.mem.integrable (by norm_num))
  refine ⟨i.comp_smul (inv_ne_zero Spatial.light_pos.ne'),?_⟩
  have a := k.total fd
  rw [vol,← mul_assoc (Species.μ.real _),Real.norm_eq_abs] at a
  have b := normalized (X:=∫ z in D, f z) (Y:=0) (t:=1) (A:=Species.μ.real (allSlots L)*6)
    (V:=V) (K:=K₀) (M:=M₀) (tol:=tol) pl (by simpa only [mul_one,mul_zero,sub_zero] using a)
  rw [mul_zero,sub_zero,mul_one] at b
  have c := (div_le_iff₀ (pow_pos pl 3)).mp ((le_abs_self _).trans b)
  change (∫ z, D.indicator f (SI.light⁻¹ • z)) ≤ _
  rw [scale_integral,integral_indicator md,mul_pow,mul_assoc,mul_comm (Λ^3)]
  exact mul_le_mul_of_nonneg_left c (pow_pos Spatial.light_pos 3).le

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
