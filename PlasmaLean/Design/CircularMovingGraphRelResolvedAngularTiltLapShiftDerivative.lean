/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapShiftWeight

/-! # The shifted ray weight differentiates to the directed light and radial remainder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt


open RelJump

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


variable {b : Kernel} {K : Space → ℝ} {t ξ s : ℝ}

namespace Triangle

theorem pull_derivative (a : Regular b) (c : ContDiff ℝ 1 K)
    (m : Fin 6 → ℝ) (t ξ : ℝ) (w : Ray) (i : Fin 6) (z : ℝ × Point) :
    HasDerivAt (fun u => pull m b K t u w i z) (debit m b K t ξ w i z) ξ := by
  let u := fun s : ℝ => t-s-z.1
  have d : HasDerivAt u (-1) ξ := by
    exact (((hasDerivAt_id' ξ).const_sub t).sub_const z.1)
  have e : HasDerivAt (fun s => z.2.1 - u s • (w:Space)) (w:Space) ξ := by
    simpa using ((d.smul_const (w:Space)).const_sub z.2.1)
  have dK := (c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ξ e
  have e' : DifferentiableAt ℝ (fun s => b s i w z.2.2) ξ :=
    ((a i).differentiable (by simp) (ξ,w,z.2.2)).comp ξ
      (differentiableAt_id.prodMk (differentiableAt_const ((w:Space),z.2.2)))
  convert (d.mul dK).mul (e'.hasDerivAt.const_mul (factor m i w z.2.2)) using 1
  · rfl
  · simp [debit,light,directed,axis,change,u]; ring

end Triangle

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
