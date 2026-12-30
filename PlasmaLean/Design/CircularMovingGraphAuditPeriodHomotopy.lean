/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodCircles
public import PlasmaLean.Design.CircularMovingGraphAuditNormalFamily

/-! # Zero vacuum period on a normal deformation by periodic homotopy -/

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

open scoped Interval
open AmbientShift
private theorem along_meridian (M : Map3) (c : ContDiff ℝ 2 M) (B : Space → Space)
    (v : ℝ) :
    Stress.meridional M B v = ∫ t in (0:ℝ)..2*π,
      ⟪B (M (t,v)),deriv (fun u => M (u,v)) t⟫ := by
  apply intervalIntegral.integral_congr
  intro t _
  have line : HasDerivAt (fun y : ℝ => (y,v)) ((1,0) : Plane) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have d : HasDerivAt (fun u => M (u,v)) (fderiv ℝ M (t,v) (1,0)) t := (c.differentiable (by norm_num) (t,v)).hasFDerivAt.comp_hasDerivAt t line
  dsimp only
  rw [d.deriv]



variable {U V L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}

omit [CompactSpace ↥K] in
theorem keep_period (o : CurvedFace)
    (inc : range o.toTestFace.map ⊆ interior K) (lift : Deformation i o K L D) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ {Φ : Space ≃ₜ Space}, (∀ y, Φ y = y + D x y) →
      ∀ {Y : Space → Space}, VacuumField (interior K) Y →
      Stress.ZeroPeriod o.toTestFace.map Y → Stress.ZeroPeriod (movedPoint Φ o) Y := by
  let W := fun z : SurfacePair × ℝ × Space => z.2.2 + z.2.1 • D z.1 z.2.2
  have c : Continuous W :=
    continuous_snd.snd.add (continuous_snd.fst.smul
      (lift.reg.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))
  have k := isCompact_Icc (a:=(0:ℝ)) (b:=1)
    |>.prod o.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨a,b,oa,_,e,f,g⟩ := generalized_tube_lemma (isCompact_singleton (x:=(0:SurfacePair))) k
    (isOpen_interior.preimage c) (by
      rintro ⟨x,s,y⟩ ⟨h,_,m⟩
      change x = 0 at h
      simpa [W,h] using inc m)
  filter_upwards [oa.mem_nhds (e rfl)] with x hx Φ eq Y vac zero v
  let V := D x ∘ o.toTestFace.map
  let T := fun p : Plane => o.toTestFace.map (p.2,v) + p.1 • V (p.2,v)
  have cm : ContDiff ℝ 2 o.toTestFace.map := o.ak.contDiff
  have cv : ContDiff ℝ 2 V := (lift.reg.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 15)).comp
    (contDiff_const.prodMk cm)
  have ch : ContDiff ℝ 2 T := by
    have r : ContDiff ℝ 2 (fun p : Plane => (p.2,v)) := by fun_prop
    exact (cm.comp r).add (contDiff_fst.smul (cv.comp r))
  have per (s t : ℝ) : T (s,t+2*π) = T (s,t) := by
    have perK : o.toTestFace.map (t+2*π,v) = o.toTestFace.map (t,v) := by
      simpa [TestFace.map] using o.emb.periodicTorus.torusMap_add_θ (t,v)
    simp only [T,V,Function.comp_apply,perK]
  have sub (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) : T (s,t) ∈ interior K :=
    g (show (x,s,o.toTestFace.map (t,v)) ∈ a ×ˢ b from ⟨hx,f ⟨hs,mem_range_self _⟩⟩)
  have path := periodic_homotopy vac isOpen_interior ch per sub
  have z : Stress.meridional o.toTestFace.map Y v = 0 := zero v
  have m : movedPoint Φ o = o.toTestFace.map + V := funext fun _ => eq _
  change Stress.meridional (movedPoint Φ o) Y v = 0
  rw [m]
  rw [along_meridian _ cm] at z
  rw [along_meridian (o.toTestFace.map + V) (cm.add cv)]
  simpa only [T,one_smul,zero_smul,add_zero,Pi.add_apply] using
    path.trans (by simpa only [T,zero_smul,add_zero] using z)

theorem add_exact {M : Plane → Space} (c : ContDiff ℝ 2 M)
    (per : ∀ t, M (2*π,t) = M (0,t)) {Y : Space → Space} (cc : ContinuousOn Y (range M))
    (z : Stress.ZeroPeriod M Y) {A : Set Space} (a : HarmonicSide A)
    (inc : range M ⊆ A) : Stress.ZeroPeriod M (Y + a.Y) := by
  intro v
  let γ := fun u : ℝ => M (u,v)
  have d : ContDiff ℝ 1 γ :=
    (c.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have cd := d.continuous_deriv le_rfl
  have jac (Z : Space → Space) (h : ContinuousOn Z (range M)) :
      IntervalIntegrable (fun t => ⟪Z (γ t),deriv γ t⟫) volume 0 (2*π) :=
    ((h.comp_continuous d.continuous (fun t => mem_range_self (t,v))).inner cd).intervalIntegrable _ _
  have j := jac a.Y a.cy.continuous.continuousOn
  have b : ∫ t in (0:ℝ)..2*π, ⟪a.Y (γ t),deriv γ t⟫ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := a.u ∘ γ) _ j]
    · simp only [Function.comp_apply,γ,per,sub_self]
    intro y _
    rw [← a.grad (γ y) (inc (mem_range_self (y,v)))]
    exact (a.cu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y
      (d.differentiable one_ne_zero y).hasDerivAt
  have zero : Stress.meridional M Y v = 0 := z _
  change Stress.meridional M (Y + a.Y) v = 0
  rw [along_meridian _ c] at zero ⊢
  simp only [Pi.add_apply,inner_add_left]
  rw [intervalIntegral.integral_add (jac Y cc) j,zero,zero_add]
  exact b

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
