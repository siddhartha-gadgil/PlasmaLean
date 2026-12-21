/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistInverse

/-! # Transfer of a strict angular derivative to local analytic lifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {C D P R : Plane → Plane} {q : Plane} {σ c : ℝ}

def slope (C D : Plane → Plane) (x : Plane) (v : Plane) (L : Plane →L[ℝ] Plane) :=
  (fderiv ℝ D v (L (fderiv ℝ C x (0,1)))).1

theorem slope_eq (a : AnalyticAt ℝ C q) (b : AnalyticAt ℝ D (P (C q)))
    (d : DifferentiableAt ℝ P (C q)) :
    deriv (fun t => (D (P (C (q.1,t)))).1) q.2 = slope C D q (P (C q)) (fderiv ℝ P (C q)) := by
  have v : HasDerivAt (fun t => (q.1,t)) ((0,1) : Plane) q.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have u := a.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 v
  have w := d.hasFDerivAt.comp_hasDerivAt q.2 u
  have e := b.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 w
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt q.2 e).deriv

def LocalTwist (W : Set Plane) (C R P : Plane → Plane) (σ c : ℝ) (q : Plane) :=
  ∃ H : Plane → Plane, AnalyticAt ℝ H q ∧ (∀ᶠ y in 𝓝 q, C (H y) = P (C y)) ∧
    H q ∈ W ∧ dist (H q) (R q) < 1 ∧ c < σ * deriv (fun t => (H (q.1,t)).1) q.2

theorem transfer {ι : Type*} {l : Filter ι} {Q : ι → Plane → Plane} {x : ι → Plane}
    {W : Set Plane} (w : W ∈ 𝓝 (R q))
    (a : AnalyticAt ℝ C q) (b : AnalyticAt ℝ D (P (C q)))
    (inv : ∀ᶠ z in 𝓝 (P (C q)), C (D z) = z)
    (e : D ∘ P ∘ C =ᶠ[𝓝 q] R) (d : DifferentiableAt ℝ P (C q))
    (tw : c < σ * deriv (fun t => (R (q.1,t)).1) q.2)
    (tx : Tendsto x l (𝓝 q)) (an : ∀ᶠ i in l, AnalyticAt ℝ (Q i) (C (x i)))
    (tv : Tendsto (fun i => Q i (C (x i))) l (𝓝 (P (C q))))
    (td : Tendsto (fun i => fderiv ℝ (Q i) (C (x i))) l (𝓝 (fderiv ℝ P (C q)))) :
    ∀ᶠ i in l, LocalTwist W C R (Q i) σ c (x i) := by
  have vert : Tendsto (fun t => (q.1,t)) (𝓝 q.2) (𝓝 q) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have eq : (fun t => (D (P (C (q.1,t)))).1) =ᶠ[𝓝 q.2] fun t => (R (q.1,t)).1 :=
    (vert.eventually e).mono fun _ h => congrArg Prod.fst h
  rw [← eq.deriv_eq,slope_eq a b d] at tw
  let S := fun z : Plane × Plane × (Plane →L[ℝ] Plane) => σ * slope C D z.1 z.2.1 z.2.2
  have cs : ContinuousAt S (q,P (C q),fderiv ℝ P (C q)) := by
    have ca : ContinuousAt (fderiv ℝ C) q := a |>.contDiffAt (n := 1)  |>.continuousAt_fderiv (by norm_num)
    have cb : ContinuousAt (fderiv ℝ D) (P (C q)) := b |>.contDiffAt (n := 1)  |>.continuousAt_fderiv (by norm_num)
    unfold S slope
    fun_prop
  have bound := (cs.tendsto.comp (tx.prodMk_nhds (tv.prodMk_nhds td))).eventually
    (lt_mem_nhds tw)
  have cr : ContinuousAt R q :=
    (b.continuousAt.comp (f := P ∘ C) (d.continuousAt.comp a.continuousAt)).congr e
  have near := (b.continuousAt.tendsto.comp tv).dist (cr.tendsto.comp tx)
  have eq0 : D (P (C q)) = R q := e.self_of_nhds
  have mem := b.continuousAt.tendsto.comp tv
  rw [eq0] at mem
  rw [eq0,dist_self] at near
  filter_upwards [tx.eventually a.eventually_analyticAt,an,tv.eventually b.eventually_analyticAt,
    tv.eventually (eventually_eventually_nhds.mpr inv),near.eventually (gt_mem_nhds one_pos),bound,
    mem.eventually w]
    with i ai qi bi hi mi si wi
  refine ⟨D ∘ Q i ∘ C,bi.comp (f := Q i ∘ C) (qi.comp ai),
    (qi.continuousAt.comp ai.continuousAt).tendsto.eventually hi,wi,mi,?_⟩
  simp only [Function.comp_apply,slope_eq ai bi qi.differentiableAt]
  exact si

end Persist

end PlasmaLean.Circular.Construction.Flow
