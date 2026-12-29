/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureUniform

/-! # Moment estimates on arbitrary cuts and bounded weighted tests -/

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

open Rel.Transfer PhaseData

variable {E : Type*} [NormedAddCommGroup E]
  {f g : Space → E} {t : ℝ}


structure ReadGap (f g : Space → E) (B : ℝ) : Prop where
  first : Integrable f
  second : Integrable g
  bound : (∫ z, ‖f z - g z‖) ≤ B

section
variable [NormedSpace ℝ E]

theorem ReadGap.cut (h : ReadGap f g B) (D : Set Space) :
    ‖(∫ z in D, f z) - ∫ z in D, g z‖ ≤ B := by
  rw [← integral_sub h.first.integrableOn h.second.integrableOn]
  exact (norm_integral_le_integral_norm _).trans ((setIntegral_le_integral
    (h.first.sub h.second).norm (ae_of_all _ fun _ => norm_nonneg _)).trans h.bound)

theorem ReadGap.whole (h : ReadGap f g B) : ‖(∫ z, f z) - ∫ z, g z‖ ≤ B := by
  simpa only [setIntegral_univ] using h.cut univ

theorem ReadGap.weighted (h : ReadGap f g B) {r : Space → ℝ} (m : Measurable r)
    (p : 0 ≤ A) (a : ∀ z, |r z| ≤ A) :
    ReadGap (fun z => r z • f z) (fun z => r z • g z) (A*B) := by
  have i (w : Space → E) (u : Integrable w) : Integrable (fun z => r z • w z) := by
    apply (u.norm.const_mul A).mono' (m.aestronglyMeasurable.smul u.aestronglyMeasurable)
    exact ae_of_all _ fun z => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_right (a z) (norm_nonneg _))
  refine ⟨i f h.first,i g h.second,?_⟩
  have j := ((h.first.sub h.second).norm.const_mul A)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) j ?_).trans ?_
  · exact ae_of_all _ fun z => by
      dsimp only
      rw [← smul_sub,norm_smul]
      exact mul_le_mul_of_nonneg_right (a z) (norm_nonneg _)
  simp only [Pi.sub_apply,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound p

end

theorem Compared.read (h : Compared U x y Λ B) (ht : t ∈ Icc 0 10)
    (a : 0 ≤ A) (m : AEStronglyMeasurable f volume) (i : Integrable g)
    (e : ∀ᵐ z, ‖f z-g z‖ ≤ A*‖U t z-sharpCells x y Λ t z‖) :
    ReadGap f g (A*B) := by
  obtain ⟨u,k⟩ := h _ ht
  have j := (u.const_mul A).mono' (m.sub i.aestronglyMeasurable) e
  refine ⟨by simpa using j.add i,i,?_⟩
  refine (integral_mono_ae j.norm (u.const_mul A) e).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left k a

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
