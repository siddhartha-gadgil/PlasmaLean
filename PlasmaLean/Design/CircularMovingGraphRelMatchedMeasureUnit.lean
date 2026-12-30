/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureBand

/-! # Converting the local squared bound to a linear error in all six species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P 10 L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}


def unitCost (x : Zone v.a c 1) (R D L f : ℝ) :=
  Real.sqrt (volume.real (ball (0:Space) 1) *
    (Species.μ.real (allSlots L) * (6*(f*(cost x R 12 * D^2)))))

theorem unit_nonneg (x : Zone v.a c 1) (R D L f : ℝ) :
    0 ≤ unitCost x R D L f := Real.sqrt_nonneg _

theorem Benchmark.unit_mass (d : 0 < D) (off : Clear v w Λ 13 b)
    (e₀ : value Y 0 = distribution x (LaunchStress.step v (Λ⁻¹ • b)))
    (h₀ : 0 ≤ P.A+10*N) (sg : Sample.Singular L rate) (tr : Trace a m U)
    (t : ℝ) (ht : t ∈ Icc 0 10) :
    IntegrableOn (fun z => ‖U t z - V t‖) (ball b 1) ∧
    (∫ z in ball b 1, ‖U t z - V t‖) ≤ unitCost x Rₘ D L g.factor * (w/Λ) := by
  obtain ⟨i,f⟩ := (g.closed_unit a m d off e₀ h₀ sg tr).1.cells _ ht
  let σ := volume.restrict (ball b 1)
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have sm : StronglyMeasurable (U t) :=
    tr.meas.comp_measurable (measurable_const.prodMk measurable_id)
  have j : MemLp (fun z => ‖U t z - V t‖) 2 σ :=
    (memLp_two_iff_integrable_sq (sm.sub stronglyMeasurable_const).norm.aestronglyMeasurable).mpr i
  refine ⟨j.integrable (by norm_num),?_⟩
  have k := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (show MemLp (fun _ => (1:ℝ)) 2 σ from memLp_const _) j
  simp only [one_mul,one_pow,σ,setIntegral_const,smul_eq_mul,mul_one] at k

  have v₀ := cost_nonneg x Rₘ 12
  have v₁ := g.factor_pos
  have u := mul_nonneg (unit_nonneg x Rₘ D L g.factor) (div_pos pw pl).le
  apply le_of_sq_le_sq _ u
  refine (k.trans (mul_le_mul_of_nonneg_left f measureReal_nonneg)).trans_eq ?_
  rw [Measure.addHaar_real_ball_center,unitCost,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
