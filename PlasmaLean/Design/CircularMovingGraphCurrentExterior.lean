/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCurrentPersistence
public import PlasmaLean.Design.CircularMovingGraphEmbedding
public import PlasmaLean.Design.CircularMeridianHomotopy
public import PlasmaLean.Design.CircularStackMeridianPeriod

/-! # Zero exterior current on small displaced surfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

private theorem collar_inside (o : CurvedFace) (po : ∀ a b, 0 < o.R a b)
    {U : Set Space} (op : IsOpen U) (inc : range o.toTestFace.map ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| < δ → ∀ q, o.merTube (r,q) ∈ U := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have sub : ({0} : Set ℝ) ×ˢ angularCell ⊆ o.merTube ⁻¹' U := by
    rintro ⟨r,q⟩ ⟨hr,_⟩
    change r = 0 at hr
    subst r
    rw [mem_preimage,o.merTube_zero]
    exact inc (mem_range_self q)
  obtain ⟨u,v,ou,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton cp
    (op.preimage (o.merTube_smooth po).continuous) sub
  obtain ⟨δ,pδ,near⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (hu (mem_singleton _)))
  refine ⟨δ,pδ,?_⟩
  intro r hr q
  obtain ⟨p,hp,e⟩ := o.tube_cell 0 q
  have eq : o.toTestFace.map p = o.toTestFace.map q := by simpa [CurvedFace.tube,CurvedFace.ray] using e
  obtain ⟨m,n,d⟩ := o.emb.injective p q eq
  have pm := periodic_add_int (f := o.meridional)
    (fun ⟨a,b⟩ => by simpa using o.meridional_first a b)
    (fun ⟨a,b⟩ => by simpa using o.meridional_second a b) p m n
  rw [← d] at pm
  have mem : o.merTube (r,p) ∈ U :=
    h (show (r,p) ∈ u ×ˢ v from ⟨near (by simpa [Metric.mem_ball,Real.dist_eq] using hr),hv hp⟩)
  simpa only [merTube,← eq,pm] using mem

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


private theorem meridian_preserved (o : CurvedFace) (po : ∀ a b, 0 < o.R a b)
    {U : Set Space} (op : IsOpen U) (inc : range o.toTestFace.map ⊆ U) :
    ∀ᶠ x in 𝓝 (0 : ScalarModes), ∀ {B : Space → Space}, VacuumField U B →
      Stress.ZeroPeriod o.toTestFace.map B →
      Stress.ZeroPeriod (o.chart (synthesis 19 x)) B := by
  obtain ⟨δ,pδ,mem⟩ := collar_inside o po op inc
  filter_upwards [synthesis_small (by norm_num : 4 ≤ 19) pδ] with x hx B vac zero v
  let V := o.velocity (synthesis 19 x)
  let H := fun p : Plane => o.toTestFace.map (p.2,v) + p.1 • V (p.2,v)
  have cm : ContDiff ℝ 2 o.toTestFace.map := o.ak.contDiff
  have cv : ContDiff ℝ 2 V :=
    (synthesis_smooth (by norm_num : 2 + 4 ≤ 19) x).smul (o.meridional_smooth po)
  have ch : ContDiff ℝ 2 H := by
    have r : ContDiff ℝ 2 (fun p : Plane => (p.2,v)) := by fun_prop
    exact (cm.comp r).add (contDiff_fst.smul (cv.comp r))
  have per (s t : ℝ) : H (s,t+2*π) = H (s,t) := by
    have perK : o.toTestFace.map (t+2*π,v) = o.toTestFace.map (t,v) := by
      simpa [TestFace.map] using o.emb.periodicTorus.torusMap_add_θ (t,v)
    simp only [H,V,CurvedFace.velocity,perK,(synthesis_periodic (s := 19) x).first,o.meridional_first]
  have sub (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) : H (s,t) ∈ U := by
    have h : |s * synthesis 19 x (t,v)| < δ := by
      rw [abs_mul,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt (hx _)
    simpa only [merTube,mul_smul,H,V,CurvedFace.velocity] using mem _ h (t,v)
  have eq := periodic_homotopy vac op ch per sub
  have z : Stress.meridional o.toTestFace.map B v = 0 := zero v
  change Stress.meridional (o.toTestFace.map + V) B v = 0
  rw [along_meridian _ cm] at z
  rw [along_meridian (o.toTestFace.map + V) (cm.add cv)]
  simpa only [H,one_smul,zero_smul,add_zero,Pi.add_apply] using
    eq.trans (by simpa only [H,zero_smul,add_zero] using z)

private theorem add_exterior {S w : ℝ → ℝ → ℝ} (emb : EmbeddedTorus S w)
    {H : Space → Space} (ch : ∀ q, ContinuousAt H (Forms.torusMap S w q))
    (z : Stress.ZeroPeriod (Forms.torusMap S w) H) (a : HarmonicSide (core S w)ᶜ) :
    Stress.ZeroPeriod (Forms.torusMap S w) (H + a.Y) := by
  have d (q : Plane) : HasFDerivAt a.u
      (innerSL ℝ (a.Y (Forms.torusMap S w q))) (Forms.torusMap S w q) := by
    have m : Forms.torusMap S w q ∈ (core S w)ᶜ := fun h =>
      pathComponentIn_subset h (mem_range_self q)
    rw [← show fderiv ℝ a.u (Forms.torusMap S w q) = innerSL ℝ (a.Y (Forms.torusMap S w q)) from
      ContinuousLinearMap.ext (a.grad _ m)]
    exact (a.cu.differentiable one_ne_zero _).hasFDerivAt
  intro v
  have int (F : Space → Space) (c : ∀ q, ContinuousAt F (Forms.torusMap S w q)) :
      IntervalIntegrable (fun t => ⟪F (Forms.torusMap S w (t,v)),
        fderiv ℝ (Forms.torusMap S w) (t,v) (1,0)⟫) volume 0 (2*π) := by
    have cf := (emb.toPeriodicC2Torus.continuous_torusForm (B := F) c).clm_apply
      (continuous_const (y := ((1,0) : Plane)))
    exact (cf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have ya : Stress.meridional (Forms.torusMap S w) a.Y v = 0 :=
    (emb.toPeriodicC2Torus.periods_eq_zero_of_gradient (fun _ => a.cy.continuous.continuousAt) d 0 v).1
  simp only [Pi.add_apply,inner_add_left]
  rw [intervalIntegral.integral_add (int H ch) (int a.Y (fun _ => a.cy.continuous.continuousAt)),
    z v,zero_add]
  exact ya

/-- Vacuum incident fields on the protected region give no net linked current on
any sufficiently small graph, even after an arbitrary exact exterior correction. -/
theorem exterior_cancellation (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (po : ∀ a u, 0 < o.R a u) (cp : IsCompact (closure (core o.R o.z)))
    (thin : ∀ x ∈ closure (core o.R o.z), Metric.infDist x mirrorAxis < 1)
    {K : Set Space} (inside : closure (core o.R o.z) ⊆ interior K) :
    ∀ᶠ x in 𝓝 (0 : ScalarModes), ∀ {S w : ℝ → ℝ → ℝ}, EmbeddedTorus S w →
      Forms.torusMap S w = o.chart (synthesis 19 x) →
      ∀ {H : Space → Space}, VacuumField (interior K) H → ∀ a : HarmonicSide (core S w)ᶜ,
        Stress.ZeroPeriod (Forms.torusMap S w) (H + a.Y) := by
  have axis : circle 0 ∈ core o.R o.z := by
    obtain ⟨δ,pδ,go'⟩ := oo
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have inc : range o.toTestFace.map ⊆ interior K := by
    apply Subset.trans _ inside
    rw [o.closure_core_eq oo]
    exact subset_union_right
  obtain ⟨δ,pδ,mem⟩ := collar_inside o po isOpen_interior inc
  filter_upwards [meridian_preserved o po isOpen_interior inc,
    synthesis_small (by norm_num : 4 ≤ 19) pδ] with x keep sm S w emb eq H vac a
  apply add_exterior emb _ _ a
  · intro q
    rw [eq]
    exact vac.contDiffOn.continuousOn.continuousAt
      (isOpen_interior.mem_nhds (mem _ (sm q) q))
  · rw [eq]
    exact keep vac (core_meridian o oo axis cp po
      (fun x hx => tube_domain (thin x hx) (le_refl (Metric.infDist x mirrorAxis))) vac inside)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
