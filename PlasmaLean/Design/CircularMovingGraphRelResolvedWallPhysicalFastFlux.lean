/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastDrive

/-! # The exact derivative of the bounded high-momentum count -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

theorem drive_probe (q : Fin 6 → ℝ) (P : ℝ) (E : Flight.Field) :
    ∃ j : ℝ → Species.Probe, RegularProbe j ∧ ∀ t z, j t z = (drive q P E t z : ℂ) := by
  obtain ⟨C,c,b⟩ := gradient_bound P
  have bound (t : ℝ) (z : Phase) : ‖(drive q P E t z : ℂ)‖ ≤ C * ‖q‖ * E.bound := by
    rw [Complex.norm_real]
    exact (drive_bound q P E b t z).trans
      (mul_le_mul_of_nonneg_left (E.size ..) (by positivity))
  let j : ℝ → Species.Probe := fun t => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => (drive q P E t z : ℂ)) (Complex.continuous_ofReal.comp (drive_cont q P E t))
    _ (bound t)
  refine ⟨j,⟨⟨_,bound⟩,?_⟩,fun _ _ => rfl⟩
  intro z
  have e : Continuous (fun t => E.val t z.1) := E.cont.comp (continuous_id.prodMk continuous_const)
  exact Complex.continuous_ofReal.comp (continuous_const.mul (e.inner continuous_const))

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}

def flux (q : Fin 6 → ℝ) (P : ℝ) (E : Flight.Field) (t : ℝ) (x : Total) :=
  ∫ z, drive q P E t z * x z ∂ν

theorem stock_reg (P : ℝ) : RegularProbe (fun _ => observe P) :=
  ⟨⟨‖observe P‖,fun _ z => (observe P).norm_coe_le_norm z⟩,fun _ => continuous_const⟩

/-- Exact signed high-tail variation. The Lorentz force enters only through
the electric dipole, and the rotational operator drops out. -/
theorem stock_deriv (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => stock P (f s))
      (stock P (reaction a f t) + flux q P (E k p u) t (f t)) t := by
  let A := E k p u
  let H := B k p D u
  obtain ⟨j,c,e⟩ := drive_probe q P A
  have y := measured_deriv m q pm A H (Pulse.gain a h δ) r.evolution.equation ht
    (stock_reg P) c (fun s z t => by
      rw [e]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (drive_path q P A m pm H s z t))
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t y).congr_deriv ?_
  simp only [map_add,map_sub,map_smul]
  change stock P (a.gain h δ t (f t)) + (Species.probe (j t) (f t)).re -
    (ρ+δ⁻¹) • stock P (f t) = _
  rw [real_probe _ _ (e t),add_sub_right_comm,← map_smul,← map_sub,a.split,map_add,
    stock_jump,add_zero]
  rfl

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
