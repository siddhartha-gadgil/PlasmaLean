/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelative
public import PlasmaLean.Design.CircularMovingGraphExteriorHarmonic
public import PlasmaLean.Design.CircularMovingGraphStackClassical

/-! # Exterior realization for a fixed incident field -/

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
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

open Metric


variable {Ψ : Space ≃ₜ Space}


theorem relative_realization (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z))) (op : IsOpen (core o.R o.z))
    (h : RegularMove Ψ) (cp : IsCompact L)
    (fix : ∀ t y, y ∉ L → D t y = 0) {t : X} (mov : ∀ y, Ψ y = y + D t y)
    {v : gradientSpace (core o.R o.z)ᶜ} (sol : WeakCorrection D (core o.R o.z)ᶜ B t v)
    {S : Set Space} (win : L ⊆ interior S)
    (inc : closure (Ψ '' core o.R o.z) ⊆ interior S) {R I : Space → Space}
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (base : EqOn B (I + a.Y) (core o.R o.z)ᶜ)
    (r : PhysicalRegion (Ψ '' (core o.R o.z)ᶜ) S (transported Ψ (B + v.val)) R)
    (cb : ContDiffOn ℝ 1 I (interior S))
    (db : ∀ x ∈ interior (Ψ '' (core o.R o.z)ᶜ) ∩ interior S, fieldDiv I x = 0)
    {ζ : Space → ℝ} (c : ContDiff ℝ 2 ζ) (k : HasCompactSupport ζ)
    (d : ∀ y ∈ Ψ '' (core o.R o.z)ᶜ, HasFDerivAt ζ (innerSL ℝ (transported Ψ I y - I y)) y) :
    ∃ g : HarmonicSide (Ψ '' (core o.R o.z)ᶜ),
      MemLp g.Y 2 (volume.restrict (Ψ '' (core o.R o.z)ᶜ)) ∧
      ∀ y ∈ interior S, I y + g.Y y = R y := by
  have f (x) (m : x ∉ L) : Ψ x = x := by rw [mov,fix t x m,add_zero]
  obtain ⟨w,eq⟩ := h.transport_correction op.measurableSet.compl cp f v c k d
  have cs : IsCompact (closure (Ψ '' core o.R o.z)) := by
    rw [← Ψ.image_closure]
    exact co.image Ψ.continuous
  have sub : (L ∪ closure (Ψ '' core o.R o.z))ᶜ ⊆ (core o.R o.z)ᶜ := by
    intro y m a
    exact m (.inr (subset_closure ⟨y,a,f y (fun l => m (.inl l))⟩))
  obtain ⟨W,cw,ew,dw,near⟩ := relative_correction D h cp fix mov sol (cp.union cs)
    subset_union_left sub (union_subset win inc) a base r cb db
  let Z := W - transported Ψ a.Y
  have cz : ContDiff ℝ 1 Z := cw.sub (h.carry a).1
  have az : (fun y => transported Ψ (I + v.val) y - I y) =ᵐ[volume.restrict
      (Ψ '' (core o.R o.z)ᶜ)] Z := by
    filter_upwards [ew,ae_restrict_mem
      (Ψ.measurableEmbedding.measurableSet_image' op.measurableSet.compl)] with y ey m
    obtain ⟨x,hx,rfl⟩ := m
    rw [show Z _ = _ from Pi.sub_apply W (transported Ψ a.Y) (Ψ x),← ey]
    simp only [transported,Ψ.symm_apply_apply,Pi.add_apply,base hx,map_add]
    abel
  have wz := EventuallyEq.trans eq az
  obtain ⟨u,cu,du⟩ := h.exterior_primitive o oo w cz wz
  obtain ⟨b,lim⟩ := far_decay D (cp.union cs) sub subset_union_left cp fix sol h mov
    cz.continuous az du
  have decay : Tendsto (fun y => u y - b + a.u (Ψ.symm y)) (cocompact Space) (𝓝 0) := by
    simpa [Function.comp_def] using (lim.sub_const b).add (a.decay.comp
      (show Tendsto Ψ.symm (cocompact Space) (cocompact Space) from Ψ.symm.map_cocompact.le))
  have m : MemLp W 2 (volume.restrict (Ψ '' (core o.R o.z)ᶜ)) := by
    have h1 : MemLp Z 2 (volume.restrict (Ψ '' (core o.R o.z)ᶜ)) := (Lp.memLp w.val).ae_eq wz
    simpa [Z] using h1.add (h.carry_integrable a ma cp f)
  have vd : EqOn (fieldDiv W) 0 (closure (interior (Ψ '' (core o.R o.z)ᶜ))) :=
    (show EqOn (fieldDiv W) 0 (interior (Ψ '' (core o.R o.z)ᶜ)) from
      fun x hx => dw x hx).closure (continuous_fieldDiv cw) continuous_const
  rw [← Ψ.image_interior,← Ψ.image_closure,exterior_closed o oo] at vd
  have ca : ContDiff ℝ 1 (a.u ∘ Ψ.symm) := a.cu.comp (h.backward.of_le (by norm_num))
  refine ⟨⟨fun y => u y - b + a.u (Ψ.symm y),W,(cu.sub contDiff_const).add ca,cw,decay,?_,
    fun x hx => vd hx⟩,m,fun y hy => ?_⟩
  · intro y hy z
    change fderiv ℝ ((fun x => u x - b) + a.u ∘ Ψ.symm) y z = _
    rw [(((du y hy).sub_const b).add (ca.differentiable one_ne_zero y).hasFDerivAt).fderiv,
      add_apply,(h.carry a).2 y hy,innerSL_apply_apply,← inner_add_left]
    simp [Z]
  · change I y + W y = R y
    rw [near hy,Pi.sub_apply,add_sub_cancel]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
