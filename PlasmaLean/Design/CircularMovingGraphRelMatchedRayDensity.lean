/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayContinuity

/-! # An exact continuity equation for the segment densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def front (g : Space → Space → E) (s : ℝ) (z y : Space) :=
  ((1-s)⁻¹)^3 • g (base (1-s) z y) y

theorem front_formula {g : Space → Space → E} {K : Set Space}
    (off : ∀ b y, y ∉ K → g b y = 0) {s : ℝ} (h : s < 1) (z : Space) :
    mix g (s,z) = ∫ y in K, front g s z y := by
  rw [start g h]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by simp [off _ _ hy])).symm

theorem Localized.front_space {g : Space → Space → E} (d : Localized g)
    (s : ℝ) : ContDiff ℝ ∞ (Function.uncurry (front g s)) := by
  have a : ContDiff ℝ ∞ (fun p : Space × Space => base (1-s) p.1 p.2) :=
    by unfold base; fun_prop
  exact contDiff_const.smul (d.smooth.comp (a.prodMk contDiff_snd))

theorem Localized.front_time {g : Space → Space → E} (d : Localized g)
    (z : Space) {s : ℝ} (h : s < 1) (y : Space) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => front g t z)) (s,y) := by
  have a : ContDiffAt ℝ ∞ (fun p : ℝ × Space => (1-p.1)⁻¹) (s,y) :=
    (contDiffAt_const.sub contDiffAt_fst).inv (sub_pos.mpr h).ne'
  have b : ContDiffAt ℝ ∞ (fun p : ℝ × Space => base (1-p.1) z p.2) (s,y) :=
    a.smul (contDiffAt_const.sub
      ((contDiffAt_const.sub (contDiffAt_const.sub contDiffAt_fst)).smul contDiffAt_snd))
  exact (a.pow 3).smul (d.smooth.contDiffAt.comp _ (b.prodMk contDiffAt_snd))

theorem Localized.initial {g : Space → Space → E} (d : Localized g)
    (y : Space) : Differentiable ℝ (fun b => g b y) :=
  (d.smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)

variable {g : Space → Space → Space} {w : Space → Space → ℝ}

/-- A local identity for the two endpoint kernels. -/
def Paired (g : Space → Space → Space) (w : Space → Space → ℝ) :=
  ∀ y b, fieldDiv (fun x => g x y) b =
    3 * w b y - fderiv ℝ (fun x => w x y) b (y-b)

/-- The derivative in segment time is the spatial divergence. No
factor singular at the terminal time appears in the conclusion. -/
theorem density_equation (d : Localized g) (e : Localized w) (p : Paired g w)
    {s : ℝ} (h : s < 1) (z : Space) :
    HasDerivAt (fun t => mix w (t,z)) (fieldDiv (fun x => mix g (s,x)) z) s := by
  obtain ⟨L,cl,lo⟩ := d.ends
  obtain ⟨K,ck,ko⟩ := e.ends
  have a : ∀ b y, y ∉ L ∪ K → g b y = 0 :=
    fun b y hy => lo b y fun a => hy (Or.inl a)
  have b : ∀ x y, y ∉ L ∪ K → w x y = 0 :=
    fun x y hy => ko x y fun c => hy (Or.inr c)
  simp_rw [front_formula a h]
  rw [compact_div (cl.union ck) (f := front g s)
    (fun _ _ _ => (d.front_space s).contDiffAt)]
  have r := compact_time (cl.union ck) (isOpen_Iio (a := (1:ℝ)))
    (f := fun t => front w t z) (fun _ ht y _ => e.front_time z ht y) h
    (g := fun y => fieldDiv (fun x => front g s x y) z)
    (fun y _ => base_continuity (d.initial y) (e.initial y) y (p y) h z)
  apply r.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds h] with t ht using front_formula b ht z

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
