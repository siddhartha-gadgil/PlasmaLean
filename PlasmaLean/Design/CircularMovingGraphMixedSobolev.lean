/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedWeakD

/-! # Recursive local Sobolev estimates on boundary windows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff



variable {U V : Set Space} {f g a u v : Space → ℝ} {T : Space}


/-- All directional weak derivatives through order n are L² on compact windows.
Tests are supported inside the domain while the windows may include the boundary. -/
def WindowH (U : Set Space) : ℕ → (Space → ℝ) → Prop
  | 0, f => WindowL2 U f
  | n+1, f => WindowH U n f ∧ ∀ T, ∃ u, WindowH U n u ∧ WeakD U f u T

variable {n : ℕ}

theorem WindowH.mem (h : WindowH U n f) : WindowL2 U f := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

theorem WindowH.one (m : WindowL2 U f) (h : ∀ T, EnergyDerivative U f T) :
    WindowH U 1 f := ⟨m,h⟩

theorem WindowH.add (h : WindowH U n f) (k : WindowH U n g) :
    WindowH U n (f+g) := by
  induction n generalizing f g with
  | zero => exact WindowL2.add h k
  | succ n ih =>
    refine ⟨ih h.1 k.1,fun T => ?_⟩
    obtain ⟨u,mu,hu⟩ := h.2 T
    obtain ⟨v,mv,hv⟩ := k.2 T
    exact ⟨_,ih mu mv,hu.add hv h.mem k.mem mu.mem mv.mem⟩

theorem WindowH.mul (h : WindowH U n f) (c : ContDiff ℝ ∞ a) :
    WindowH U n (a*f) := by
  induction n generalizing f a with
  | zero => exact WindowL2.mul h c.continuous
  | succ n ih =>
    refine ⟨ih h.1 c,fun T => ?_⟩
    obtain ⟨u,mu,hu⟩ := h.2 T
    have b : ContDiff ℝ ∞ (fun x => fderiv ℝ a x T) :=
      (c.fderiv_right (by simp)).clm_apply contDiff_const
    exact ⟨_,(ih mu c).add (ih h.1 b),hu.mul h.mem mu.mem (c.of_le (by simp))⟩

theorem WindowH.sub (h : WindowH U n f) (k : WindowH U n g) :
    WindowH U n (f-g) := by
  rw [show f-g = f+(fun _ => (-1:ℝ))*g from funext fun x => by simp [sub_eq_add_neg]]
  exact h.add (k.mul contDiff_const)

theorem WindowH.restrict_eq (h : WindowH U n f) (mu : MeasurableSet U)
    (mv : MeasurableSet V) (inc : V ⊆ U) (e : EqOn g f V) : WindowH V n g := by
  induction n generalizing f g with
  | zero =>
    intro K cp
    apply MemLp.ae_eq _ (h.mem.restrict inc K cp)
    filter_upwards [ae_restrict_mem (mv.inter cp.measurableSet)] with x hx using (e hx.1).symm
  | succ n ih =>
    refine ⟨ih h.1 e,fun T => ?_⟩
    obtain ⟨u,m,d⟩ := h.2 T
    exact ⟨u,ih m (fun _ _ => rfl),d.restrict_eq mu inc e⟩

theorem WindowH.restrict (h : WindowH U n f) (mu : MeasurableSet U)
    (mv : MeasurableSet V) (inc : V ⊆ U) : WindowH V n f :=
  h.restrict_eq mu mv inc (fun _ _ => rfl)

/-- Cartesian control in a moving frame, on a subdomain of the energy domain. -/
def VectorH (V : Set Space) (n : ℕ) (w : gradientSpace U) : Prop :=
  ∀ e : Space, WindowH V n (fun x => ⟪e,w.val x⟫)

theorem VectorH.row {w : gradientSpace U} (h : VectorH V n w)
    {Z : Space → Space} (c : ContDiff ℝ ∞ Z) :
    WindowH V n (fun x => ⟪Z x,w.val x⟫) := by
  have b (i : Fin 3) : WindowH V n ((fun x => Z x i) * fun x => ⟪coordVec i,w.val x⟫) :=
    (h _).mul ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp c)
  have eq (x : Space) : Z x = Z x 0 • coordVec 0 + Z x 1 • coordVec 1 + Z x 2 • coordVec 2 := by
    ext i
    fin_cases i <;> simp
  refine (congrArg (WindowH V n) ?_).mp (((b 0).add (b 1)).add (b 2))
  funext x
  simp only [Pi.add_apply,Pi.mul_apply]
  conv_rhs => rw [eq,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left]

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
