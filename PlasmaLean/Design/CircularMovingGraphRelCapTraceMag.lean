/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapTrace

/-! # Blow-up at moving points of the corrected interfaces -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace PlanarCap
open MaxwellGroup

theorem state_limit {U : ℕ → MaxwellGroup.State} {Y : Space → MaxwellGroup.Fiber}
    {C : ℝ} (b : ∀ n, ∀ᵐ x, ‖U n x‖ ≤ C)
    (l : ∀ᵐ x, Tendsto (fun n => U n x) atTop (𝓝 (Y x))) (a : Space) (R : ℝ) :
    ∃ V : MaxwellGroup.State, (∀ᵐ x, x ∈ ball a R → V x = Y x) ∧
      Tendsto (fun n => localization a R (U n)) atTop (𝓝 (localization a R V)) := by
  have m := aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun n => ⇑(U n)) (fun n => (Lp.memLp (U n)).aestronglyMeasurable) l
  have y : ∀ᵐ x, ‖Y x‖ ≤ C := by
    filter_upwards [l,ae_all_iff.mpr b] with x d g
    exact le_of_tendsto d.norm (.of_forall g)
  have i : MemLp ((ball a R).indicator Y) 2 volume := by
    apply (memLp_indicator_const (s:=ball a R) 2 measurableSet_ball.nullMeasurableSet C
      (Or.inr measure_ball_lt_top.ne)).mono' (m.indicator measurableSet_ball)
    filter_upwards [y] with x e
    by_cases h : x ∈ ball a R <;> simp [h,e]
  let V : MaxwellGroup.State := i.toLp _
  have j : ∀ᵐ x, x ∈ ball a R → V x = Y x := by
    filter_upwards [i.coeFn_toLp] with x e h
    exact e.trans (indicator_of_mem h _)
  refine ⟨V,j,?_⟩
  have z : ∀ᵐ x, localization a R V x = (ball a R).indicator Y x := by
    filter_upwards [localized a R V,j] with x e g
    change localize a R V x = _
    rw [e]
    by_cases h : x ∈ ball a R <;> simp [h,g]
  have int : Integrable ((ball a R).indicator (fun _ => (C+C)^2)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  refine l2lim (f:=fun n => (ball a R).indicator (⇑(U n)))
    (.of_forall fun n => localized a R (U n)) ?_ int ?_
  · filter_upwards [l,z] with x d e
    rw [e]
    by_cases h : x ∈ ball a R
    · simp only [indicator_of_mem h]; exact d
    simp [h]
  filter_upwards with n
  filter_upwards [b n,z,y] with x d e g
  rw [e]
  by_cases h : x ∈ ball a R
  · simp only [indicator_of_mem h]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add d g)) 2
  simp [h]

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    (v : TraceVacuum l j A B D E) (H : Space → Space)
    {L : ℕ → ℝ} {c d : ℕ → Space} {z w : Space} {I O : Set Space}

open Classical in
def launchProfile (z : Space) (I O : Set Space) (x : Space) :=
  magnetic (if x ∈ I then v.F z - H z else if x ∈ O then v.G z - H z else v.correction.Y z)

theorem field_limit (hc : ∀ x ∈ K, ContinuousAt H x)
    (p : Tendsto L atTop atTop) (a : Tendsto c atTop (𝓝 z))
    (b : Tendsto d atTop (𝓝 w)) (si : SideLimit L c d (core v.R v.z) I)
    (so : SideLimit L c d (core v.S v.w) O) :
    ∀ᵐ x, Tendsto (fun n => magnetic ((v.field H-H) (zoom L c d x n))) atTop
      (𝓝 (launchProfile v H z I O x)) := by
  classical
  filter_upwards [si,so] with x hi ho
  have e := zoom_limit p a b x
  unfold launchProfile
  by_cases i : x ∈ I
  · rw [ite_eq_left i]
    have m := mem_closure_of_tendsto e (hi.mono fun _ k => k.mpr i)
    have f := v.coreVac.contDiffOn.continuousOn.continuousAt
      (v.coreVac.isOpen.mem_nhds (v.dom.first m))
    have g := hc _ (interior_subset (v.inside (subset_closure (v.nested m))))
    apply (magnetic.continuous.continuousAt.tendsto.comp ((f.sub g).tendsto.comp e)).congr'
    filter_upwards [hi] with n t
    simp [TraceVacuum.field,t.mpr i]
  rw [ite_eq_right i]
  by_cases o : x ∈ O
  · rw [ite_eq_left o]
    have m := mem_closure_of_tendsto e (ho.mono fun _ k => k.mpr o)
    have r : z ∉ core v.R v.z := by
      intro h
      obtain ⟨n,u,t⟩ := ((e.eventually (v.dom.oi.mem_nhds h)).and hi).exists
      exact i (t.mp u)
    have f := v.shellVac.contDiffOn.continuousOn.continuousAt
      (v.shellVac.isOpen.mem_nhds (v.dom.middle ⟨m,r⟩))
    have g := hc _ (interior_subset (v.inside m))
    apply (magnetic.continuous.continuousAt.tendsto.comp ((f.sub g).tendsto.comp e)).congr'
    filter_upwards [hi,ho] with n t j
    simp [TraceVacuum.field,mt t.mp i,j.mpr o]
  rw [ite_eq_right o]
  apply ((magnetic.continuous.comp v.correction.cy.continuous).continuousAt.tendsto.comp e).congr'
  filter_upwards [hi,ho] with n t j
  simp [TraceVacuum.field,mt t.mp i,mt j.mp o]

variable {α : Preparation} {κ : ℝ} {X : Zone α κ 1} {Y : Zone α κ 0.9}
    {e η M P R C : ℝ} {f : ℕ → Total} {U : ℕ → MaxwellGroup.State}

theorem magnetic_limit (hc : ∀ x ∈ K, ContinuousAt H x) (bd : LaunchCap.Bounds v H C)
    (p : Tendsto L atTop atTop) (a : Tendsto c atTop (𝓝 z))
    (b : Tendsto d atTop (𝓝 w)) (si : SideLimit L c d (core v.R v.z) I)
    (so : SideLimit L c d (core v.S v.w) O)
    (init : ∀ n, Initialized v H X Y e η M P R (L n) (f n) (U n))
    (x : Space) (r : ℝ) :
    ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball x r → V y = launchProfile v H z I O y) ∧
      Tendsto (fun n => localization x r (MaxwellGroup.Kernel.moved (-center L c d n) (U n)))
        atTop (𝓝 (localization x r V)) := by
  have eq (n) : ∀ᵐ y, MaxwellGroup.Kernel.moved (-center L c d n) (U n) y =
      magnetic ((v.field H-H) (zoom L c d y n)) := by
    filter_upwards [MaxwellGroup.Kernel.moved_ae (-center L c d n) (U n),
      (measurePreserving_add_left volume (center L c d n)).quasiMeasurePreserving.ae
        (init n).2.2.1] with y t j
    rw [t,sub_neg_eq_add,add_comm]
    exact j
  apply state_limit (C:=C)
  · intro n
    filter_upwards [eq n] with y h
    rw [h]
    exact bd.step _
  filter_upwards [field_limit v H hc p a b si so,ae_all_iff.mpr eq] with y h r
  exact h.congr' (.of_forall fun n => (r n).symm)

end PlanarCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
