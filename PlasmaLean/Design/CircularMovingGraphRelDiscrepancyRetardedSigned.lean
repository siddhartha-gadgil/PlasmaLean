/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedCut

/-! # Subtraction and axial stability of the retarded input -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column.Sheet Column.Change.Wedge
variable {t R B : ℝ} {D : Set Space} {χ : Space → ℝ}
    {m : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {c : Coordinates}
    {u : Fin 6 → Remove.Domain → ℝ} {f : Cone.Box}
    {F Q F' Q' : Slots ℝ} {G G' : Slots Space}

theorem plain_restrict (χ : Space → ℝ) (Q : Slots ℝ) (R : ℝ) (x : Spacetime) :
    plain (restrictSlots χ Q) R x = |χ x.snd| * plain Q R x := by
  simp only [plain,restrictSlots,smul_eq_mul,abs_mul,integral_const_mul,Finset.mul_sum]

theorem Data.restrict (h : Data t R D F Q G c u f B) (nn : 0 ≤ B)
    (cc : Continuous χ) (bd : ∀ x, |χ x| ≤ 1) :
    Data t R D (restrictSlots χ F) (restrictSlots χ Q) (restrictSlots χ G) c u f B := by
  have s : AEStronglyMeasurable (fun y : XP => χ y.1.snd) (phaseMeasure t R D) :=
    (show Continuous (fun y : XP => χ y.1.snd) by fun_prop).aestronglyMeasurable
  have k : ∀ᵐ y ∂phaseMeasure t R D, ‖χ y.1.snd‖ ≤ 1 :=
    Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact bd _
  refine ⟨fun i => (h.phase i).bdd_smul 1 s k,fun i => (h.source i).bdd_smul 1 s k,
    fun i => (h.force i).bdd_smul 1 s k,?_,?_,?_⟩
  · intro i
    filter_upwards [h.diff i] with y e
    rw [restrictSlots,smul_eq_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bd _)).trans e
  · filter_upwards [h.reaction] with x e
    rw [plain_restrict,plain_restrict,mul_left_comm B]
    exact mul_le_mul_of_nonneg_left e (abs_nonneg _)
  · intro i
    filter_upwards [h.velocity i] with y e
    rw [restrictSlots,restrictSlots,norm_smul,Real.norm_eq_abs,smul_eq_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans ?_
    rw [mul_left_comm _ B,mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_of_le_one_left (f.nonneg ..) (bd _)) _) nn

/-- Weak formulation on tests that vanish at terminal time, with an arbitrary
launch functional. Only its values on the axial window enter the difference. -/
def SingleLaw (t R : ℝ) (D : Set Space) (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (F Q : Slots ℝ) (G : Slots Space) (χ : Space → ℝ) (init : Weight → ℝ) : Prop :=
  ∀ φ : Weight, (∀ i, ContDiff ℝ 2 (φ i)) → (∀ i, HasCompactSupport (φ i)) →
    (∀ i y, φ i (t,y) = 0) →
    (∀ i z, z.1 ∈ Icc 0 t → φ i z ≠ 0 → z.2.1 ∈ D ∩ Function.support χ) →
    (∀ i, Integrable (equation m rate F Q G φ i) (phaseMeasure t R D)) ∧
    (∑ i, ∫ y, equation m rate F Q G φ i y ∂phaseMeasure t R D) = -init φ

theorem equation_sub (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (F Q F' Q' : Slots ℝ) (G G' : Slots Space) (φ : Weight) (i : Fin 6) (y : XP) :
    equation m rate (F-F') (Q-Q') (G-G') φ i y =
      equation m rate F Q G φ i y - equation m rate F' Q' G' φ i y := by
  let a := Average.V (m i) y.2
  have e : (F i y-F' i y, (F i y-F' i y) • a,G i y-G' i y) =
      (F i y,F i y • a,G i y) - (F' i y,F' i y • a,G' i y) := by
    rw [sub_smul]; rfl
  simp only [equation,Pi.sub_apply]
  erw [e,map_sub]
  ring

theorem SingleLaw.sub {init : Weight → ℝ} (h : SingleLaw t R D m rate F Q G χ init)
    (h' : SingleLaw t R D m rate F' Q' G' χ init) :
    SignedLaw t R D m rate (F-F') (Q-Q') (G-G') χ := by
  intro φ s k v d
  obtain ⟨i,a⟩ := h φ s k v d
  obtain ⟨i',a'⟩ := h' φ s k v d
  have e (j : Fin 6) : equation m rate (F-F') (Q-Q') (G-G') φ j =
      equation m rate F Q G φ j - equation m rate F' Q' G' φ j :=
    funext fun y => equation_sub m rate F Q F' Q' G G' φ j y
  refine ⟨fun j => by rw [e]; exact (i j).sub (i' j),?_⟩
  simp_rw [e, Pi.sub_apply]
  simp_rw [fun j => integral_sub (i j) (i' j)]
  rw [Finset.sum_sub_distrib,a,a',sub_self]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
