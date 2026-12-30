/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureFieldFar

/-! # A local joint estimate on the Maxwell first and second moments -/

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

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}


namespace FieldCost

def mix (Y : MaxwellGroup.State) (x : Space) := ‖Y x‖+‖Y x‖^2
def price (A : ℝ) := Real.sqrt (volume.real (ball (0:Space) 1) * A) + A

theorem price_nonneg (a : 0 ≤ A) : 0 ≤ price A := add_nonneg (Real.sqrt_nonneg _) a
theorem mix_nonneg (Y : MaxwellGroup.State) (x : Space) : 0 ≤ mix Y x :=
  add_nonneg (norm_nonneg _) (sq_nonneg _)

theorem integrable_sq (Y : MaxwellGroup.State) : Integrable (fun x => ‖Y x‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp Y).aestronglyMeasurable).mp (Lp.memLp Y)

theorem integrable_mix (Y : MaxwellGroup.State) {D : Set Space} (h : volume D ≠ ⊤) :
    IntegrableOn (mix Y) D := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr h
  exact (((Lp.memLp Y).restrict D).norm.integrable (by norm_num)).add
    (integrable_sq Y).integrableOn

theorem local_mix {Y : MaxwellGroup.State} (n : 0 ≤ A) (h : r ∈ Icc (0:ℝ) 1)
    (k : ‖localization b 1 Y‖^2 ≤ A*r^2) :
    IntegrableOn (mix Y) (ball b 1) ∧ (∫ x in ball b 1, mix Y x) ≤ price A*r := by
  have : IsFiniteMeasure (volume.restrict (ball b 1)) := isFiniteMeasure_restrict.mpr
    measure_ball_lt_top.ne
  have p := ((Lp.memLp Y).restrict (ball b 1)).norm
  have q := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (show MemLp (fun _ => (1:ℝ)) 2 (volume.restrict (ball b 1)) from memLp_const _) p
  simp only [one_mul,one_pow,setIntegral_const,smul_eq_mul,mul_one] at q
  rw [local_norm,ballEnergy] at k
  refine ⟨integrable_mix Y measure_ball_lt_top.ne,?_⟩
  unfold mix price
  rw [integral_add (p.integrable (by norm_num)) (integrable_sq Y).integrableOn,add_mul]
  refine add_le_add ?_ (k.trans (mul_le_mul_of_nonneg_left (by nlinarith [h.1,h.2]) n))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) h.1)
  refine (q.trans (mul_le_mul_of_nonneg_left k measureReal_nonneg)).trans_eq ?_
  rw [Measure.addHaar_real_ball_center,mul_pow,Real.sq_sqrt (by positivity)]
  ring

end FieldCost

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
