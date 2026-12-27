/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphForceTrace

/-! # Recovering the negative-time equation from the inverse law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields Filter
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q : ℝ}

/-- Forward uniqueness and the inverse identity determine the entire orbit. -/
theorem ModalFlow.all_times (F : ModalFlow B ψ m q) (c : ContDiff ℝ 1 B)
    (s : ContDiff ℝ 2 ψ) (z : V) (y : PhasePoint) (t : ℝ) :
    HasDerivAt (fun u => F.run z u y) (force B ψ (q/m) z (F.run z t y)) t := by
  let f := force B ψ (q/m) z
  let X := F.run z
  have d (x : PhasePoint) (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt (fun r => X r x) (f (X u x)) u := by
    have p := F.path z x u
    exact (p.position u (right_mem_Icc.mpr hu)).prodMk (p.velocity u (right_mem_Icc.mpr hu))
  have sem (x : PhasePoint) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      X b (X a x) = X (b+a) x := by
    let u (r : ℝ) := X r (X a x)
    let v (r : ℝ) := X (r+a) x
    have du (r : ℝ) (hr : 0 ≤ r) : HasDerivAt u (f (u r)) r := d _ _ hr
    have dv (r : ℝ) (hr : 0 ≤ r) : HasDerivAt v (f (v r)) r :=
      HasDerivAt.comp_add_const r a (d x (r+a) (add_nonneg hr ha))
    have cu : ContinuousOn u (Icc 0 b) := fun r hr => (du r hr.1).continuousAt.continuousWithinAt
    have cv : ContinuousOn v (Icc 0 b) := fun r hr => (dv r hr.1).continuousAt.continuousWithinAt
    have cp := (isCompact_Icc.image_of_continuousOn cu).union
      (isCompact_Icc.image_of_continuousOn cv)
    obtain ⟨_,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cp
      (force_smooth c s (q/m) z).locallyLipschitz.locallyLipschitzOn
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f)
      (s := fun _ => u '' Icc 0 b ∪ v '' Icc 0 b) (fun _ _ => lip)
      cu (fun r hr => (du r hr.1).hasDerivWithinAt)
      (fun _ hr => Or.inl (mem_image_of_mem u (Ico_subset_Icc_self hr)))
      cv (fun r hr => (dv r hr.1).hasDerivWithinAt)
      (fun _ hr => Or.inr (mem_image_of_mem v (Ico_subset_Icc_self hr)))
      (by simp [u,v,X,F.start]) (right_mem_Icc.mpr hb)
  rcases le_or_gt 0 t with ht|ht
  · exact d _ _ ht
  let a := 1-t
  have eq (r : ℝ) (hr : r ∈ Ioo (-a) 0) : X r y = X (r+a) (X (-a) y) := by
    have e := sem (X (-a) y) (r+a) (-r) (by linarith [hr.1]) (neg_nonneg.mpr hr.2.le)
    rw [neg_add_cancel_left] at e
    have inv : X a (X (-a) y) = y := by simpa [X] using F.inverse z (-a) y
    rw [inv] at e
    exact (congrArg (X r) e.symm).trans (by simpa [X] using F.inverse z (-r) (X (r+a) (X (-a) y)))
  have lt : -a < t := by unfold a; linarith
  change HasDerivAt (fun u => X u y) (f (X t y)) t
  rw [eq t ⟨lt,ht⟩]
  have h := HasDerivAt.comp_add_const t a (d (X (-a) y) (t+a) (by linarith))
  exact h.congr_of_eventuallyEq (by filter_upwards [Ioo_mem_nhds lt ht] with r hr; exact eq r hr)

/-- Phase volume is invariant without any additional assumptions on the modal flow. -/
theorem ModalFlow.preserves (F : ModalFlow B ψ m q) (c : ContDiff ℝ 1 B)
    (s : ContDiff ℝ 2 ψ) (z : V) (t : ℝ) :
    MeasurePreserving (F.run z t) ((volume : Measure Space).prod volume)
      ((volume : Measure Space).prod volume) :=
  F.preserves_of_ode c s z (F.all_times c s z) t

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
