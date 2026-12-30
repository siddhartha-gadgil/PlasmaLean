/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodBoundary

/-! # Smallness conditions in one neighbourhood of a chosen normal lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit
open CoilControl.Newton TraceAudit ShapeAudit ShapeDerivative TraceProduct
variable {i o : CurvedFace} {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
    {l p q : ℝ} {j : loopSpan K n μ}

open AmbientShift
variable {U V L T : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)} {η : ℝ}

def Interior (F P : Space → Space) (l η : ℝ) (T : Set Space) : Prop :=
  ∀ y ∈ T, ‖P y - (l • F) y‖ < η ∧ ‖fderiv ℝ P y - fderiv ℝ (l • F) y‖ < η

omit [CompactSpace ↥K] in
theorem interior_bound (b : Base i o U V K F G H) (d : Deformation i o K L D)
    (cp : IsCompact T) (su : T ⊆ core i.R i.z \ L) (pl : 0 < l) (pe : 0 < η) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ (Φ : Space ≃ₜ Space), (∀ y, Φ y = y + D x y) →
      ∀ a, WeakCorrection D (core i.R i.z) F x a →
      ∀ (S : Set Space) (P : Space → Space), closure (Φ '' core o.R o.z) ⊆ interior S →
        PhysicalRegion (Φ '' core i.R i.z) S (transported Φ (F + a.val)) P →
        Interior F (l • P) l η T := by
  obtain ⟨W,op,sw,c⟩ := b.cf.regular
  filter_upwards [b.core_limit d cp su (div_pos pe pl)] with x g Φ e a ha S P h u y m
  have f : DifferentiableAt ℝ F y := (c.contDiffAt (op.mem_nhds (sw
    ⟨subset_closure (su m).1,b.inside (subset_closure (b.dom.nested (su m).1))⟩))).differentiableAt
      (by norm_num)
  have p := u.regular.differentiable (by norm_num) y
  obtain ⟨r,t⟩ := g Φ e a ha S P h u y m
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_of_nonneg pl.le,
    fderiv_const_smul p,fderiv_const_smul f]
  erw [← smul_sub l (fderiv ℝ P y) (fderiv ℝ F y),norm_smul,Real.norm_of_nonneg pl.le]
  exact ⟨(lt_div_iff₀' pl).mp r,(lt_div_iff₀' pl).mp t⟩

structure Pending (v : Values i o j) (l η : ℝ) (T L : Set Space)
    (D : SurfacePair →ₗ[ℝ] (Space → Space)) (F G H : Space → Space) (w : Knobs K n μ) : Prop where
  small : ∀ {Φ : Space ≃ₜ Space}, (∀ t, Φ t = t + D (-w.1.1) t) →
    RegularMove Φ → Small i o D w.1.1 Φ η L
  room : Room v l η w
  ctrl : |w.1.2| < η
  physical : Realized v l D L F G H w
  core_bound : ∀ (Φ : Space ≃ₜ Space), (∀ y, Φ y = y + D (-w.1.1) y) →
    ∀ a, WeakCorrection D (core i.R i.z) F (-w.1.1) a →
    ∀ (S : Set Space) (P : Space → Space), closure (Φ '' core o.R o.z) ⊆ interior S →
      PhysicalRegion (Φ '' core i.R i.z) S (transported Φ (F + a.val)) P →
      Interior F (l • P) l η T
  ext : ∀ {Φ : Space ≃ₜ Space}, (∀ y, Φ y = y + D (-w.1.1) y) →
      ∀ {Y : Space → Space}, VacuumField (interior K) Y →
      Stress.ZeroPeriod o.toTestFace.map Y → Stress.ZeroPeriod (movedPoint Φ o) Y

theorem pending {v : Values i o j} (b : Base i o U V K F G H) (d : Deformation i o K L D)
    (ev : ∀ᶠ w in 𝓝 (0,j), Realized v l D L F G H w)
    (cp : IsCompact T) (su : T ⊆ core i.R i.z \ L) (pl : 0 < l) (pe : 0 < η) :
    ∀ᶠ w in 𝓝 (0,j), Pending v l η T L D F G H w := by
  have x : Tendsto (fun w : Knobs K n μ => w.1.1) (𝓝 (0,j)) (𝓝 (0:Pair)) := continuousAt_fst.fst
  have y : Tendsto (fun w : Knobs K n μ => -w.1.1) (𝓝 (0,j)) (𝓝 (0:Pair)) := by simpa using x.neg
  have t : Tendsto (fun w : Knobs K n μ => |w.1.2|) (𝓝 (0,j)) (𝓝 (0:ℝ)) := by
    simpa using (show ContinuousAt (fun w : Knobs K n μ => |w.1.2|) (0,j) from
      continuousAt_fst.snd.abs).tendsto
  have k : range o.toTestFace.map ⊆ interior K := by
    apply Subset.trans _ b.inside
    rw [o.closure_core_eq b.oo]
    exact subset_union_right
  filter_upwards [x.eventually (near_small d pe),room v l pe,t.eventually (gt_mem_nhds pe),
    ev,y.eventually (interior_bound b d cp su pl pe),y.eventually (keep_period o k d)]
    with w m r h g c e using ⟨m,r,h,g,c,e⟩
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
