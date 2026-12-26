/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingDoubleExtension
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! # Gluing local primitives from exact boundary values -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData



open Metric


theorem foot_exists :
    ∃ foot : Space → Space, ∀ q : Plane, ∃ u : Space → Plane,
      Tendsto u (𝓝 (i.toTestFace.map q)) (𝓝 q) ∧
      ∀ᶠ x in 𝓝 (i.toTestFace.map q), foot x = i.toTestFace.map (u x) := by
  obtain ⟨d,pd,sep⟩ := i.tube_separated
  let f (x : Space) := ∃ p : BoxPoint, |p.1| < d ∧ i.tube p = x
  classical
  let foot := fun x => if h : f x then i.toTestFace.map h.choose.2 else x
  refine ⟨foot,fun q => ?_⟩
  obtain ⟨D,a,l,r,_⟩ := i.tube_inverse q
  have b : D (i.toTestFace.map q) = (0,q) := by simpa [tube,ray] using l.self_of_nhds
  refine ⟨fun x => (D x).2,by simpa [b] using a.continuousAt.snd.tendsto,?_⟩
  have small : ∀ᶠ x in 𝓝 (i.toTestFace.map q), |(D x).1| < d :=
    a.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [b] using pd))
  filter_upwards [r,small] with x hx sx
  have h : f x := ⟨D x,sx,hx⟩
  rw [show foot x = _ from dite_eq_left h]
  exact (sep _ _ h.choose_spec.1 sx _ _ (h.choose_spec.2.trans hx.symm)).2

private def segmentValue (B : Space → Space) (x y : Space) :=
  ∫ t in (0:ℝ)..1, inner ℝ (B (x + t • (y-x))) (y-x)

private theorem segment_eq {B : Space → Space} {f : Space → ℝ} {z : Space} {r : ℝ}
    (df : ∀ p ∈ ball z r, HasFDerivAt f (innerSL ℝ (B p)) p)
    (cb : ContinuousOn B (ball z r)) {x y : Space} (hx : x ∈ ball z r) (hy : y ∈ ball z r) :
    segmentValue B x y = f y - f x := by
  let g := fun t : ℝ => x + t • (y-x)
  have h (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : g t ∈ ball z r := by
    rw [uIcc_of_le zero_le_one] at ht
    have e : g t = (1-t) • x + t • y := by unfold g; module
    rw [e]
    exact convex_ball z r hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have d (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (f ∘ g) (inner ℝ (B (g t)) (y-x)) t := by
    have dg : HasDerivAt g (y-x) t := by
      simpa [g] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    exact (df _ (h t ht)).comp_hasDerivAt t dg
  have c : Continuous g := by unfold g; fun_prop
  have ci : ContinuousOn (fun t => inner ℝ (B (g t)) (y-x)) (uIcc (0:ℝ) 1) :=
    (cb.comp c.continuousOn h).inner continuousOn_const
  simpa [segmentValue,g] using intervalIntegral.integral_eq_sub_of_hasDerivAt d ci.intervalIntegrable

theorem collar_potential {Ω : Set Space} {B : Space → Space} {φ : Space → ℝ}
    (vac : VacuumField Ω B) (sub : range i.toTestFace.map ⊆ Ω)
    (cφ : ContDiff ℝ 2 φ)
    (pull : ∀ q, torusForm B i.R i.z q = fderiv ℝ (φ ∘ i.toTestFace.map) q) :
    ∃ g : Space → ℝ, ∀ x ∈ range i.toTestFace.map, ∀ᶠ y in 𝓝 x,
      HasFDerivAt g (innerSL ℝ (B y)) y := by
  obtain ⟨foot,footval⟩ := i.foot_exists
  let g := fun x => φ (foot x) + segmentValue B (foot x) x
  refine ⟨g,?_⟩
  rintro _ ⟨q,rfl⟩
  let K := i.toTestFace.map
  have kq := sub (mem_range_self q)
  have ct : ClosedTest Ω B :=
    ⟨Ω,vac.isOpen,Subset.rfl,vac.contDiffOn.of_le (by norm_num),vac.curl_eq_zero⟩
  obtain ⟨f,hf⟩ := ct.local_form _ kq
  obtain ⟨r,pr,inc⟩ := Metric.mem_nhds_iff.mp (inter_mem (vac.isOpen.mem_nhds kq) hf)
  have df (x) (hx : x ∈ ball (K q) r) : HasFDerivAt f (innerSL ℝ (B x)) x := by
    have h := (inc hx).2
    have e : fderiv ℝ f x = innerSL ℝ (B x) := ContinuousLinearMap.ext (fun v => (h v).1)
    rw [← e]
    exact (h 0).2.hasFDerivAt
  have ck : ContDiff ℝ 2 K := i.ak.contDiff
  obtain ⟨d,pd,small⟩ := Metric.mem_nhds_iff.mp
    ((ck.continuous.tendsto q) (ball_mem_nhds (K q) pr))
  have dk (p : Plane) := ck.differentiable (by norm_num) p
  have dφ : Differentiable ℝ (φ ∘ K) :=
    (cφ.differentiable (by norm_num)).comp (ck.differentiable (by norm_num))
  have dfk (p : Plane) (hp : p ∈ ball q d) :
      HasFDerivAt (f ∘ K) (fderiv ℝ (φ ∘ K) p) p := by
    rw [← show torusForm B i.R i.z p = fderiv ℝ (φ ∘ K) p from pull p]
    exact (df _ (small hp)).comp p (dk p).hasFDerivAt
  obtain ⟨a,ha⟩ := isOpen_ball.exists_eq_add_of_fderiv_eq (convex_ball q d).isPreconnected
    (fun p hp => (dfk p hp).differentiableAt.differentiableWithinAt)
    dφ.differentiableOn (fun p hp => (dfk p hp).fderiv)
  obtain ⟨u,lim,val⟩ := footval q
  have same : g =ᶠ[𝓝 (K q)] (fun x => f x - a) := by
    filter_upwards [ball_mem_nhds (K q) pr,lim (ball_mem_nhds q pd),val] with x hx hu he
    change foot x = K (u x) at he
    have e : f (K (u x)) = φ (K (u x)) + a := ha hu
    unfold g
    rw [he,segment_eq df (vac.contDiffOn.continuousOn.mono (fun _ h => (inc h).1))
      (small hu) hx,e]
    ring
  filter_upwards [same.eventuallyEq_nhds,ball_mem_nhds (K q) pr] with x h hx
  exact ((df x hx).sub_const a).congr_of_eventuallyEq h

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
