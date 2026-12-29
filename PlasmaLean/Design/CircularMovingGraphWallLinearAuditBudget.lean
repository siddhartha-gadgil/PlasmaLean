/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditMajorant

/-! # Uniform graph costs under inward smoothing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Mollify

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space} {t : ℝ}
  {X R : ShellL2 D} {w : L2box D ℝ}

open Metric
variable {G : Space → ℝ} {L : ℝ}
variable {M C : ℝ} {x y : Space}

def Tests (B : Space → Space) (X R : ShellL2 D) (w : L2box D ℝ) :=
  ∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
    green D X w φ = 0 ∧ (∫ y in D, advect B X R φ y) = 0

theorem postprocess (s : WallPath.Side D B) (b : Growth D V B M)
    {Z : Space → Space} (c : ContDiff ℝ 1 Z) (hx : x ∈ D) {H : ℝ}
    (z : ‖Z x‖ ≤ H) (h : ‖fieldDiv Z x‖ ≤ H)
    (a : ‖fderiv ℝ Z x (B x)‖ ≤ H) :
    ‖frozen Z B x‖ ≤ (1+M+M)*H := by
  have p := b.pos
  have t := WallPath.transport_eq (c.differentiable one_ne_zero x) (b.smooth x hx) (s.div x hx)
  rw [eq_sub_of_add_eq t.symm,WallPath.transport]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) ((fderiv ℝ B x).le_opNorm _)).trans
  rw [norm_smul]
  exact (add_le_add (add_le_add a (mul_le_mul h (b.field x hx) (norm_nonneg _)
    ((norm_nonneg _).trans h))) (mul_le_mul (b.dfield x hx) z (norm_nonneg _) p)).trans_eq
      (by ring)

theorem common (s : WallPath.Side D B) (r : ContDiff ℝ 1 V)
    (b : Growth D V B M) (u : Tests B X R w) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x ∈ D,
      let H := C * (scale t * near D (source X R w) ((1+M)*t) x)
      let Z := motion V t X
      ‖Z x‖ ≤ H ∧ ‖fieldDiv Z x‖ ≤ H ∧ ‖frozen Z B x‖ ≤ H := by
  let := finite s.cp
  have g := (source_mem X R w).integrable (by norm_num)
  obtain ⟨A,_,a⟩ := majorant b X R w
  refine ⟨(1+M+M)*A,?_⟩
  intro t p x hx
  obtain ⟨i,j⟩ := u _ (smooth_mask r t x)
  have f := a t p x hx
  have z : ‖motion V t X x‖ ≤ A * (scale t * near D (source X R w) ((1+M)*t) x) :=
    by_majorant s.md g (fun y hy => (f y hy).1)
  have d := by_majorant s.md g (fun y hy => (f y hy).2.1)
  have e := by_majorant s.md g (fun y hy => (f y hy).2.2)
  rw [← (div_identity s.cp r p x i).2] at d
  rw [← (speed_identity s r p x j).2] at e
  have m := b.pos
  have l := le_mul_of_one_le_left ((norm_nonneg _).trans z)
    (show 1 ≤ (1+M+M) by linarith)
  dsimp only
  rw [mul_assoc]
  exact ⟨z.trans l,d.trans l,postprocess s b (motion_smooth s.cp r p X) hx z d e⟩

theorem budget (s : WallPath.Side D B) (r : ContDiff ℝ 1 V) (u : Tests B X R w) :
    ∃ K : ℝ, ∀ t : ℝ, 0 < t →
      Load.energy D (motion V t X) ≤ K ∧ Load.energy D (frozen (motion V t X) B) ≤ K ∧
      (∫ y in D, fieldDiv (motion V t X) y ^ 2) ≤ K := by
  obtain ⟨M,b⟩ := growth s r
  obtain ⟨C,a⟩ := common s r b u
  have g := source_mem X R w
  have q := add_nonneg zero_le_one b.pos
  refine ⟨(C * volumeFactor (1+M))^2 * ∫ y in D, source X R w y ^ 2,?_⟩
  intro t p
  have h := a t p
  refine ⟨uniform_sq s.cp s.md g q p (fun _ _ => norm_nonneg _) (fun x hx => (h x hx).1),
    uniform_sq s.cp s.md g q p (fun _ _ => norm_nonneg _) (fun x hx => (h x hx).2.2),?_⟩
  simpa only [Real.norm_eq_abs,sq_abs] using uniform_sq s.cp s.md g q p
    (F:=fun y => ‖fieldDiv (motion V t X) y‖)
    (fun _ _ => norm_nonneg _) (fun x hx => (h x hx).2.1)

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
