/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalCombine

/-! # A common family on the uniform space and on the coil control space -/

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
open Stress Fields.CylAlgebra TraceProduct ShapeAudit CircleAudit
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable [CompactSpace ↥K] {n : ℕ} {μ l p q : ℝ} {j : loopSpan K n μ}

structure Shared (v : Values i o j) (d : Data i o (restrictJet K n μ j)) (l : ℝ) : Prop where
  a : ∀ w, v.A (outward i l w) = d.A (embed K n μ w)
  b : ∀ w, v.B (outward i l w) = d.B (embed K n μ w)
  c : ∀ w, v.C (outward i l w) = d.C (embed K n μ w)
  e : ∀ w, v.D (outward i l w) = d.E (embed K n μ w)

theorem Base.full (base : Base i o U V K F G H) (lift : Deformation i o K L D)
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
    ∃ (v : Values i o j) (d : Data i o (restrictJet K n μ j)), Shared v d l ∧
      (∀ᶠ w in 𝓝 (0,restrictJet K n μ j), d.models l D L F G H w) ∧ (∀ᶠ w in 𝓝 (0,j), Realized v l D L F G H w) ∧
      ∃ (f : Space → ℝ) (g : loopSpan K n μ → HarmonicSide (core o.R o.z)ᶜ), ContDiff ℝ 2 f ∧
        i.ProjectedChange tr v.A v.B (periodPath Pair j) (l⁻¹ • (longitudeField + gradient f)) ∧
        v.incident g l ∧ ∀ d, v.motion d
          (spectral_shape i o base.oi base.oo base.dom.ci base.dom.co base.nest (le_refl 19) d) := by
  obtain ⟨_,f,cf',dir⟩ := shell_direction i pi shell mem
  obtain ⟨A,B,C,E,ca,cb,cc,ce,ri,ro,paths,ground⟩ := base.paths lift pl ji jo ix iy ox oy
  have ext := ground.exterior base lift away j.val I ci vi a ma b agree
  obtain ⟨g,M,cm,mg,tan,t0,resp⟩ := base.vary lift away pl
  let R := restrictJet K n μ
  let T : Pair → Operator (loopSpan K n μ) := fun x => (M x).comp R
  have ct : ContDiffAt ℝ 1 T 0 := narrow cm n μ
  let data := combine (R j) A B C E M ca cb cc ce cm ri ro
  have real : ∀ᶠ w in 𝓝 (0,R j), data.models l D L F G H w := by
    apply data.realize lift (A := A) (B := B) (C := C) (E := E) (T := M)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ground _ resp
    filter_upwards [ext] with x hx
    exact exterior_congr hx (fun y => (code_eval (R j) y).symm)
  have response : ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ w : loopSpan K n μ, ExteriorTrace l w.val
      (o.normalChart (synthesis 19 x.2)) (fun r => tr.field r (T x w)) := by
    filter_upwards [resp] with x hx w
    exact exterior_congr (hx (R w)) (fun y => code_eval (R w) y)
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
  have shared : Shared val data l := by
    refine ⟨fun _ => rfl,outward_shell i pl pf B,outward_shell i pl pf C,?_⟩
    intro w
    change E (-w.1.1) + M (-w.1.1) (R (w.2-j)) =
      E (-w.1.1) + M (-w.1.1) (R w.2 - R j)
    exact congrArg (fun y => E (-w.1.1) + M (-w.1.1) y) (map_sub R w.2 j)
  refine ⟨val,data,shared,real,realize val lift pl pf rfl rfl rfl rfl ground ext response,
    f,g ∘ R,cf',⟨_,shell_period i A B j c ri,?_⟩,
      ⟨fun y => mg (R y),fun y => tan (R y),?_⟩,?_⟩
  · intro r
    simpa only [c,mul_smul,Pi.smul_apply,real_inner_smul_left] using
      congrArg (fun x : ℝ => l⁻¹ * x) (dir r).symm
  · intro y
    exact ⟨shell_incident i A B j c y,outer_incident j c C E T o y _ (t0 (R y))⟩
  · intro d
    exact control_pressure j c A B C E T (paths d).1 (paths d).2



end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
