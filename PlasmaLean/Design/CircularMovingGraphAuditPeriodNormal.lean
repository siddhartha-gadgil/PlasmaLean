/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodIntrinsic
public import PlasmaLean.Design.CircularMovingGraphAuditNormalReference

/-! # Pressure-corrected coils in outward unit-normal coordinates -/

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

open AmbientShift CircleAudit
variable {U V Z N : Set Space} {I : Space → Space}
    {a : HarmonicSide (core o.R o.z)ᶜ}

/-- The normal extension and the trace family are fixed first. In `Coils` the
circles precede the common positive radius. The four traces and both frame
bounds in `Realization.boundary` refer to the actual normal deformation. -/
theorem normal_coils (r : ReferenceStack i o l μ p q U V Z) (hp : 0 < μ) (pl : 0 < l)
    {τ I₀ : ℝ} (limit : |I₀| ∈ Ioo 0 τ)
    (cal : ∀ φ, Stress.meridional i.toTestFace.map (l • i.Y) φ = μ*I₀)
    (e : IncidentAudit.Germ o Z N I a) (inside : closure (core o.R o.z) ⊆ interior K)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ core o.R o.z ∪ N) (inc : K ⊆ core s.R s.z)
    {V₀ : Set Space} (op : IsOpen V₀)
    (ai : range i.toTestFace.map ⊆ V₀) (ao : range o.toTestFace.map ⊆ V₀) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space)
      (h : X K) (v : Data i o h),
      L ⊆ V₀ ∧ Deformation i o K L D ∧
      (∃ C > (0:ℝ), ∀ k ≤ 15, ∀ x y, ‖iteratedFDeriv ℝ k (D x) y‖ ≤ C * ‖x‖) ∧
      (∀ y : K, h.val y = l • I y) ∧ v.Result l μ p q ∧
      (∀ᶠ w in 𝓝 (0,h), v.models l D L i.X i.Y (I + a.Y) w) ∧
      ∀ T : Set Space, IsCompact T → T ⊆ core i.R i.z \ V₀ →
        ∀ η > (0:ℝ), ∀ W ∈ 𝓝 (0,h),
        ∃ ζ : ℝ, |ζ| = 1 ∧ Coils v l μ p q η τ I₀ ζ T L D (I + a.Y) W := by
  have b := germ_base r pl e inside (inc.trans (subset_closure.trans sc))
  let A : Set Space := (V₀ ∩ interior K) \ ({circle 0} : Set Space)
  have oa : IsOpen A := (op.inter isOpen_interior).sdiff isClosed_singleton
  have mi : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq r.oi]
    exact subset_union_right
  have mo : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq r.oo]
    exact subset_union_right
  have si : range i.toTestFace.map ⊆ A := by
    intro x m
    refine ⟨⟨ai m,inside (subset_closure (r.nest (mi m)))⟩,?_⟩
    rintro (rfl : x = circle 0)
    exact pathComponentIn_subset b.axis m
  have so : range o.toTestFace.map ⊆ A := by
    intro x m
    refine ⟨⟨ao m,inside (mo m)⟩,?_⟩
    rintro (rfl : x = circle 0)
    exact pathComponentIn_subset (r.dom.nested b.axis) m
  obtain ⟨D,L,sub,d⟩ := b.deform oa (sdiff_subset.trans inter_subset_right) si so
  have away : circle 0 ∉ L := fun m => (sub m).2 rfl
  obtain ⟨j,v,data,eq,sh,ev,real,res,at_zero,shape,det⟩ :=
    germ_family r pl hp e inside s out cp radius thin sc inc d away 0
  have hsub := inc.trans (subset_closure.trans sc)
  have hj : j.val = jet K 0 (l • I) := eq.trans
    (jet_smul 0 (fun x m => (e.vac.analyticOnNhd x (hsub m)).contDiffAt) l).symm
  have span : InSpan j :=
    CircleAudit.vacuum_circles le_rfl isClosed_closure s out cp radius thin sc (e.vac.smul l) inc hp hj
  have nz : j.val ≠ 0 := by
    rw [eq]
    exact reference_jet_ne o 0 pl inside b.oo e.vac hsub a (fun _ _ => rfl) b.ho
  have atK (y : K) : (restrictJet K 0 μ j).val y = l • I y := by
    change jetValue j.val y = _
    rw [eq]
    exact congrArg (l • ·) (jetValue_vacuum e.vac hsub 0 y)
  have ll : L ⊆ V₀ := sub.trans (sdiff_subset.trans inter_subset_left)
  have lin : Linearized v l p q := ⟨v.physical_smooth l p q,at_zero,shape,det⟩
  exact ⟨D,L,_,data,ll,d,LiftAudit.uniform_bound (n:=15) d.reg d.compact d.fix,atK,res,ev,
    fun T ct st _ pe _ nw => intrinsic_coils r hp pl b d away real lin sh ev span nz s out cp inc ct
      (fun _ h => ⟨(st h).1,fun m => (st h).2 (ll m)⟩) pe limit cal nw⟩

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
