/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodVacuum
public import PlasmaLean.Design.CircularMovingGraphAuditPeriodFlux
public import PlasmaLean.Design.CircularMovingGraphAuditNormalBalance

/-! # Conditions imposed before solving on the two true normal graphs -/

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

structure Small (i o : CurvedFace) (D : SurfacePair →ₗ[ℝ] (Space → Space))
    (x : SurfacePair) (Φ : Space ≃ₜ Space) (η : ℝ) (L : Set Space) : Prop where
  regular : RegularMove Φ
  fixed : EqOn Φ id Lᶜ
  named : ∀ y, Φ y = y + D (-x) y
  first : ∀ z, Φ (i.toTestFace.map z) = i.toTestFace.map z - synthesis 19 x.1 z • i.N z
  last : ∀ z, Φ (o.toTestFace.map z) = o.toTestFace.map z - synthesis 19 x.2 z • o.N z
  height : ‖x.1‖ + ‖x.2‖ < η
  jets : ∀ k ≤ 15, ∀ z, ‖iteratedFDeriv ℝ k (fun y => Φ y - y) z‖ < η

omit [CompactSpace ↥K] in
theorem near_small (d : Deformation i o K L D) (p : 0 < η) :
    ∀ᶠ y in 𝓝 (0:SurfacePair), ∀ {Φ : Space ≃ₜ Space},
      (∀ t, Φ t = t + D (-y) t) → RegularMove Φ → Small i o D y Φ η L := by
  obtain ⟨C,_,b⟩ := LiftAudit.uniform_bound (n:=15) d.reg d.compact d.fix
  have norm : ∀ᶠ x in 𝓝 (0:SurfacePair), C*‖x‖ < η :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simpa using p))
  have height : ∀ᶠ x in 𝓝 (0:SurfacePair), ‖x.1‖+‖x.2‖ < η :=
    (continuousAt_fst.norm.add continuousAt_snd.norm).eventually (gt_mem_nhds (by simpa using p))
  filter_upwards [norm,height] with x e f Φ eq r
  refine ⟨r,?_,eq,?_,?_,f,?_⟩
  · intro y h
    rw [eq,d.fix _ _ h,add_zero,id_eq]
  · intro z
    rw [eq,map_neg,Pi.neg_apply,d.first,sub_eq_add_neg]
  · intro z
    rw [eq,map_neg,Pi.neg_apply,d.second,sub_eq_add_neg]
  intro k hk z
  rw [show (fun y => Φ y - y) = D (-x) by funext y; rw [eq,add_sub_cancel_left]]
  exact (b _ hk (-x) z).trans_lt (by rwa [norm_neg])

def samples (v : Values i o j) (l : ℝ) (w : Knobs K n μ) : TraceTuple :=
  let z := outward i l w
  (w.1.1,v.A z,v.B z,v.C z,v.D z)

theorem near_samples (v : Values i o j) (l : ℝ) {E : Set TraceTuple} (h : NearTraces i o E) :
    ∀ᶠ w in 𝓝 (0,j), samples v l w ∈ E := by
  have u : Tendsto (outward i l) (𝓝 (0,j)) (𝓝 (0,j)) := by
    simpa using (show Continuous (outward (K:=K) (n:=n) (μ:=μ) i l) from
      (coordinates i l).continuous).continuousAt (x := (0,j)) |>.tendsto
  have c : Tendsto (samples v l) (𝓝 (0,j)) (𝓝 (0,v.A (0,j),v.B (0,j),v.C (0,j),v.D (0,j))) :=
    continuousAt_fst.fst.tendsto.prodMk_nhds ((v.a.continuousAt.tendsto.comp u).prodMk_nhds
      ((v.b.continuousAt.tendsto.comp u).prodMk_nhds
       ((v.c.continuousAt.tendsto.comp u).prodMk_nhds (v.d.continuousAt.tendsto.comp u))))
  apply c
  exact h _ _ _ _ (fun z => (v.vi z).1) (fun z => (v.vi z).2)
    (fun z => (v.vo z).1) (fun z => (v.vo z).2)
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
