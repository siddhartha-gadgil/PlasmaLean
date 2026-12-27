/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDaughtersExtend

public import PlasmaLean.Design.CircularMovingGraphRelColumnCellPacketTest

/-! # Classical laboratory daughter profiles from the common loss and birth process -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
open Kernel Kernel.Local

variable {b t : ℝ} {F : ℝ → Space → ℝ}

variable {a : Preparation} {c N : ℝ} {z : Zone a c N}
    (D : PacketPath 10 z.deuterons) (T : PacketPath 10 z.tritons)
    {out : Space × Space → Direction → Space} (A : ProductChart out)

def daughters (t : ℝ) := A.source c (0.01*N) (D.f t) (T.f t)

theorem daughters_smooth : ContDiff ℝ 1 (Function.uncurry (daughters D T A)) :=
  A.smooth_source_family (n:=1) c contDiff_const D.smooth T.smooth

theorem daughters_support (t : ℝ) : Function.support (daughters D T A t) ⊆ A.outputBox :=
  A.marginal_support (pair_support _ _ _ _)

theorem daughters_test (o : Channel out) (ht : t ∈ Icc (0:ℝ) 10)
    {g : Space → ℝ} (cg : Continuous g) {B : ℝ} (bg : ∀ x, ‖g x‖ ≤ B) :
    (∫ x, daughters D T A t x * g x) = cellTest z t (observe out g) := by
  have pq : 0 ≤ 0.01*N := by linarith [z.density.1]
  have k := scaledRate_bound z.fit (0.01*N)
  have p (w : Space × Space) : 0 ≤ scaledRate c (0.01*N) w :=
    mul_nonneg pq (accepted_range z.fit _).1
  have := (z.fuel_rotation ht).1.finite
  have := (z.fuel_rotation ht).2.finite
  simp_rw [mul_comm (daughters D T A t _)]
  rw [daughters,A.source_test o z.fit pq (D.population ht) (T.population ht) cg.measurable bg,
    k.gain_test p (D.population ht) (T.population ht) o.continuous cg.measurable bg,
    ← count_eq_laws (D.population ht) (T.population ht),D.law ht,T.law ht]
  rfl

def drawn (θ : ℝ) (out : Space × Space → Direction → Space) (z : Draw) :=
  out (momenta θ z.1) z.2

theorem daughters_emission (o : Channel out) (mo : Measurable (drawn a.θ out))
    (ht : t ∈ Icc (0:ℝ) 10) {g : Space → ℝ} (cg : Continuous g)
    {B : ℝ} (bg : ∀ x, ‖g x‖ ≤ B) :
    (∫ x, daughters D T A t x * g x) =
      ∫ x, g x ∂emits a.ht c (0.01*N) z.u z.v (drawn a.θ out) t := by
  rw [daughters_test D T A o ht cg bg,cellTest,
    reaction_eq z ht (observe_measurable o.continuous cg.measurable)]
  exact (Kernel.emission z.d mo cg.measurable ((norm_nonneg _).trans (bg 0))
    (fun x _ => bg _) (P:=observe out g ∘ momenta a.θ) (fun _ _ => rfl) ht).symm

theorem daughter_law (o : Channel out) (mo : Measurable (drawn a.θ out))
    (pb : 0 ≤ b) (ht : t ∈ Icc (0:ℝ) 10) {g : Space → ℝ} (cg : Continuous g)
    (sg : HasCompactSupport g) :
    (∫ x, daughter b (daughters D T A) t x * g x) =
      ∫ x, g x ∂population a.ht c (0.01*N) z.u z.v (drawn a.θ out) b t := by
  obtain ⟨B,bg⟩ := sg.exists_bound_of_continuous cg
  rw [daughter_test b (daughters_smooth D T A).continuous ht.1 cg sg,population,
    (event_source z.d mo).formula pb cg.measurable ((norm_nonneg _).trans (bg 0))
      (fun _ _ _ => bg _) ht.1]
  apply congrArg (exp (-(b*t)) * ·)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  exact congrArg (exp (b*s) * ·)
    (daughters_emission D T A o mo (Icc_subset_Icc_right ht.2 hs) cg bg)
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
