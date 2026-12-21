/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFlow
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Continuity of the toroidal-time velocity and its transverse derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

def point (p : ℝ × Plane) := Axis.position p.1 p.2.1 p.2.2

def speedOf (B : Space → Space) (t : ℝ) (z : Plane) :=
  let v := B (Axis.position t z.1 z.2)
  ((1+z.1)*radial t v / angular t v,(1+z.1)*v 2 / angular t v)

theorem point_smooth : ContDiff ℝ 1 point := by
  unfold point Axis.position Axis.circle
  fun_prop

private def raw (p : (ℝ × Plane) × Space) : Plane :=
  ((1+p.1.2.1)*radial p.1.1 p.2 / angular p.1.1 p.2,
   (1+p.1.2.1)*p.2 2 / angular p.1.1 p.2)

private theorem raw_regular {p : (ℝ × Plane) × Space} (pos : 0 < angular p.1.1 p.2) :
    ContDiffAt ℝ 1 raw p ∧ ContinuousAt (fun y : (ℝ × Plane) × Space => angular y.1.1 y.2) p := by
  have co (i : Fin 3) : ContDiffAt ℝ 1 (fun y : (ℝ × Plane) × Space => y.2 i) p :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp p contDiffAt_snd
  have sn : ContDiffAt ℝ 1 (fun y : (ℝ × Plane) × Space => sin y.1.1) p := by fun_prop
  have cs : ContDiffAt ℝ 1 (fun y : (ℝ × Plane) × Space => cos y.1.1) p := by fun_prop
  have a : ContDiffAt ℝ 1 (fun y : (ℝ × Plane) × Space => angular y.1.1 y.2) p :=
    (sn.neg.mul (co 0)).add (cs.mul (co 1))
  have r : ContDiffAt ℝ 1 (fun y : (ℝ × Plane) × Space => radial y.1.1 y.2) p :=
    (cs.mul (co 0)).add (sn.mul (co 1))
  have l : ContDiffAt ℝ 1 (fun y : (ℝ × Plane) × Space => 1+y.1.2.1) p := by fun_prop
  exact ⟨((l.mul r).div a pos.ne').prodMk ((l.mul (co 2)).div a pos.ne'),a.continuousAt⟩

theorem speed_smooth {B : Space → Space} {p : ℝ × Plane} (sm : ContDiffAt ℝ 1 B (point p))
    (pos : 0 < angular p.1 (B (point p))) : ContDiffAt ℝ 1 (Function.uncurry (speedOf B)) p :=
  (raw_regular (p := (p,B (point p))) pos).1.comp p
    (f := fun x => (x,B (point x))) (contDiffAt_id.prodMk (sm.comp p point_smooth.contDiffAt))

private theorem speed_deriv {B : Space → Space} {p : ℝ × Plane}
    (d : DifferentiableAt ℝ B (point p)) (pos : 0 < angular p.1 (B (point p))) :
    fderiv ℝ (speedOf B p.1) p.2 =
    ((fderiv ℝ raw (p,B (point p))).comp ((ContinuousLinearMap.id ℝ (ℝ × Plane)).prod
      ((fderiv ℝ B (point p)).comp (fderiv ℝ point p)))).comp
        (ContinuousLinearMap.inr ℝ ℝ Plane) := by
  have dx := (hasFDerivAt_id p).prodMk
    (d.hasFDerivAt.comp p (point_smooth.differentiable one_ne_zero p).hasFDerivAt)
  have dr := ((raw_regular (p := (p,B (point p))) pos).1.differentiableAt one_ne_zero).hasFDerivAt
  have dy : HasFDerivAt (fun y => (p.1,y)) (ContinuousLinearMap.inr ℝ ℝ Plane) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
  exact ((dr.comp p dx).comp p.2 dy).fderiv

theorem speed_tendsto {ι : Type*} {l : Filter ι} {B : ι → Space → Space}
    {p : ι → ℝ × Plane} {B₀ : Space → Space} {p₀ : ℝ × Plane}
    (hp : Tendsto p l (𝓝 p₀))
    (di : ∀ᶠ i in l, DifferentiableAt ℝ (B i) (point (p i)))
    (d₀ : DifferentiableAt ℝ B₀ (point p₀))
    (val : Tendsto (fun i => B i (point (p i))) l (𝓝 (B₀ (point p₀))))
    (der : Tendsto (fun i => fderiv ℝ (B i) (point (p i))) l (𝓝 (fderiv ℝ B₀ (point p₀))))
    (pos : 0 < angular p₀.1 (B₀ (point p₀))) :
    (∀ᶠ i in l, 0 < angular (p i).1 (B i (point (p i)))) ∧
    Tendsto (fun i => speedOf (B i) (p i).1 (p i).2) l (𝓝 (speedOf B₀ p₀.1 p₀.2)) ∧
    Tendsto (fun i => fderiv ℝ (speedOf (B i) (p i).1) (p i).2) l
      (𝓝 (fderiv ℝ (speedOf B₀ p₀.1) p₀.2)) := by
  have pair := hp.prodMk_nhds val
  obtain ⟨sm,ca⟩ := raw_regular (p := (p₀,B₀ (point p₀))) pos
  have ok : ∀ᶠ i in l, 0 < angular (p i).1 (B i (point (p i))) :=
    (ca.tendsto.comp pair).eventually (lt_mem_nhds pos)
  refine ⟨ok,sm.continuousAt.tendsto.comp pair,?_⟩
  rw [speed_deriv d₀ pos]
  have dm := (point_smooth.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hp
  have dr := (sm.continuousAt_fderiv one_ne_zero).tendsto.comp pair
  let T := fun y : (((ℝ × Plane) × Space) →L[ℝ] Plane) ×
      (Space →L[ℝ] Space) × ((ℝ × Plane) →L[ℝ] Space) =>
    (y.1.comp ((ContinuousLinearMap.id ℝ (ℝ × Plane)).prod (y.2.1.comp y.2.2))).comp
        (ContinuousLinearMap.inr ℝ ℝ Plane)
  have ct : Continuous T := by
    unfold T
    have eq (L : (ℝ × Plane) →L[ℝ] Space) :
        (ContinuousLinearMap.id ℝ (ℝ × Plane)).prod L =
        ContinuousLinearMap.inl ℝ (ℝ × Plane) Space +
          (ContinuousLinearMap.inr ℝ (ℝ × Plane) Space).comp L := by
      ext y <;> simp
    simp only [eq]
    exact (continuous_fst.clm_comp (continuous_const.add (continuous_const.clm_comp
      ((continuous_fst.comp continuous_snd).clm_comp
        (continuous_snd.comp continuous_snd))))).clm_comp continuous_const
  refine (ct.continuousAt.tendsto.comp (dr.prodMk_nhds (der.prodMk_nhds dm))).congr' ?_
  filter_upwards [di,ok] with i hi oi
  exact (speed_deriv hi oi).symm

end PlasmaLean.Circular.Construction.Flow.Persist
