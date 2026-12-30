/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalTogether

/-! # The normal-graph family and all three differentiated pressure controls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit
open Stress Fields.CylAlgebra TraceProduct ShapeAudit

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable [CompactSpace ↥K] {n : ℕ} {μ l p q : ℝ} {j : loopSpan K n μ}

theorem Base.family (base : Base i o U V K F G H) (lift : Deformation i o K L D)
    (away : circle 0 ∉ L) (pi : ∀ a b, 0 < i.R a b)
    {I : Space → Space} (ci : ContDiffOn ℝ 2 I (interior K))
    (vi : ∀ x ∈ interior K, fieldCurl I x = 0 ∧ fieldDiv I x = 0)
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (b : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (agree : ∀ y : K, jetValue j.val y = l • I y)
    (pl : 0 < l) (ji : i.BaseJump l μ p q) (jo : o.BaseJump l μ q 0)
    (ix : FaceVacuum i i.X) (iy : FaceVacuum i i.Y)
    (ox : FaceVacuum o o.X) (oy : FaceVacuum o o.Y)
    {Ω : Set Space} (shell : VacuumField Ω i.Y)
    (mem : ∀ r, i.toTestFace.map r ∈ Ω) (pf : 0 < flowPeriod i) :
    ∃ v : Values i o j, (∀ᶠ w in 𝓝 (0,j), Realized v l D L F G H w) ∧
      ∃ (f : Space → ℝ) (g : loopSpan K n μ → HarmonicSide (core o.R o.z)ᶜ), ContDiff ℝ 2 f ∧
        i.ProjectedChange tr v.A v.B (periodPath Pair j) (l⁻¹ • (longitudeField + gradient f)) ∧
        v.incident g l ∧ ∀ d, v.motion d
          (spectral_shape i o base.oi base.oo base.dom.ci base.dom.co base.nest (le_refl 19) d) := by
  let : CompleteSpace (loopSpan K n μ) :=
    (show IsClosed (loopSpan K n μ : Set (Jet K n)) from isClosed_closure).completeSpace_coe
  let Q := fun z : loopSpan K n μ => l⁻¹ • loop_field z
  have vac (z) : VacuumField (interior K) (Q z) :=
    (loop_field_vacuum z).smul l⁻¹
  have obs (x) (hx : x ∈ interior K) : ∃ R : loopSpan K n μ →L[ℝ] Space, ∀ z, R z = Q z x := by
    obtain ⟨R,e⟩ := loop_field_point (n := n) (μ := μ) x (interior_subset hx)
    exact ⟨l⁻¹ • R,fun z => by simp [Q,e]⟩
  obtain ⟨g,mg,reg,curl,div,point,tan⟩ := incident_background i o base.oi base.oo base.dom.co base.nest base.inside Q vac obs
  obtain ⟨_,f,cf',dir⟩ := shell_direction i pi shell mem
  obtain ⟨A,B,C,E,ca,cb,cc,ce,ri,ro,paths,ground⟩ := base.paths lift pl ji jo ix iy ox oy
  have ext := ground.exterior base lift away j.val I ci vi a ma b agree
  obtain ⟨T,ct,t0,response⟩ := normal_incident_family i o lift away base.dom base.oi base.oo
    base.nest base.inside (fun z => Q z + (g z).Y) reg curl point tan (fun z => z.val) Q
      (fun z => (vac z).contDiffOn)
      (fun z x m => ⟨(vac z).curl_eq_zero x m,(vac z).div_eq_zero x m⟩)
      (fun z y => by
        change jetValue z.val y = l • l⁻¹ • loop_field z y
        rw [loop_field_eval,smul_inv_smul₀ pl.ne'])
      (fun z => ⟨g z,mg z,fun _ _ => rfl⟩) div
  let c := l⁻¹ * (flowPeriod i)⁻¹
  obtain ⟨u,v,w,z⟩ := smooth_controls j c A B C E T ca cb cc ce ct
  have ii : tr.Reference i (innerControl A) (shellControl c B) (0,j) := by
    intro r
    simpa only [innerControl,shellControl,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,one_smul]
      using ri r
  have oo : tr.Reference o (shellControl c C) (outerControl j E T) (0,j) := by
    intro r
    simpa only [shellControl,outerControl,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,one_smul,
      sub_self,map_zero] using ro r
  let val : Values i o j := ⟨innerControl A,shellControl c B,shellControl c C,
    outerControl j E T,u,v,w,z,ii,oo⟩
  refine ⟨val,realize val lift pl pf rfl rfl rfl rfl ground ext response,
    f,g,cf',⟨_,shell_period i A B j c ri,?_⟩,⟨mg,tan,?_⟩,?_⟩
  · intro r
    simpa only [c,mul_smul,Pi.smul_apply,real_inner_smul_left] using
      congrArg (fun x : ℝ => l⁻¹ * x) (dir r).symm
  · intro y
    exact ⟨shell_incident i A B j c y,outer_incident j c C E T o y _ (t0 y)⟩
  · intro d
    exact control_pressure j c A B C E T (paths d).1 (paths d).2

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
