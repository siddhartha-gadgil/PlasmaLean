/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalPlasma

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodNear

/-! # The common physical fields on both moving normal graphs -/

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
variable {U V L T Ω : Set Space} {F G H Y : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)} {η I σ ζ : ℝ}

structure Realization (i o : CurvedFace) (l μ p q η I σ ζ : ℝ) (L T Ω : Set Space)
    (D : SurfacePair →ₗ[ℝ] (Space → Space)) (F Y : Space → Space)
    (x : Pair) (s : ℝ) where
  Φ : Space ≃ₜ Space
  P : Space → Space
  Q : Space → Space
  h : HarmonicSide (Φ '' core o.R o.z)ᶜ
  moving : Small i o D x Φ η L
  scalar : |s| < η
  fixed : EqOn Φ id T
  contained : T ⊆ Φ '' core i.R i.z
  accuracy : Interior F P l η T
  boundary : Boundary i o l μ p q η Φ P Q (Y + h.Y)
  vacuum : Three i o Φ Ω P Q (Y + h.Y)
  finite : MemLp h.Y 2 (volume.restrict (Φ '' core o.R o.z)ᶜ)
  decay : FarAudit.Decay h.u h.Y
  equilibrium : Equilibrium Ω μ
    (pres (Φ '' core i.R i.z) (Φ '' core o.R o.z) p q)
    (field (Φ '' core i.R i.z) (Φ '' core o.R o.z) P Q (Y + h.Y))
  zero : Stress.ZeroPeriod (movedPoint Φ i) P
  middle₁ : ∀ φ, σ * Stress.meridional (movedPoint Φ i) Q φ = (1+s)*μ*I
  middle₂ : ∀ φ, ζ * Stress.meridional (movedPoint Φ o) Q φ = (1+s)*μ*I
  outer : Stress.ZeroPeriod (movedPoint Φ o) (Y + h.Y)

/-- Neumann representatives in both plasma cells at the indicated normal
displacement. This is the conclusion of `Deformation.plasma` on a neighbourhood. -/
def PlasmaAt (i o : CurvedFace) (D : SurfacePair →ₗ[ℝ] (Space → Space))
    (F G : Space → Space) (l : ℝ) (x : SurfacePair) : Prop :=
  ∀ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) → RegularMove Φ →
      ∀ (a : gradientSpace (core i.R i.z)) (b : gradientSpace (core o.R o.z \ core i.R i.z))
        (S : Set Space) (P Q : Space → Space), closure (Φ '' core o.R o.z) ⊆ interior S →
        PhysicalRegion (Φ '' core i.R i.z) S (transported Φ (F + a.val)) P →
        PhysicalRegion (Φ '' (core o.R o.z \ core i.R i.z)) S (transported Φ (G + b.val)) Q →
        ∀ s : ℝ, Neumann (Φ '' core i.R i.z) (l • F) (l • P) ∧
          Neumann (Φ '' (core o.R o.z \ core i.R i.z))
            ((1+s) • l • G) ((1+s) • l • Q)

/-- The same fields as in the physical solution solve the two Neumann
problems and realize each of the four trace series. The last equality is
for the actual coil field plus the actual exterior potential correction. -/
structure Realization.Matches {x : Pair} {s : ℝ}
    (r : Realization i o l μ p q η I σ ζ L T Ω D F Y x s) (K : Set Space)
    (G : Space → Space) (A B C E : VectorModes) : Prop where
  inside : closure (r.Φ '' core o.R o.z) ⊆ interior K
  edge : range (movedPoint r.Φ o) ⊆ K
  coreC : ContDiff ℝ 1 r.P
  shellC : ContDiff ℝ 1 r.Q
  coreV : VacuumField (r.Φ '' core i.R i.z) r.P
  shellV : VacuumField (interior (r.Φ '' (core o.R o.z \ core i.R i.z))) r.Q
  first : Neumann (r.Φ '' core i.R i.z) (l • F) r.P
  middle : Neumann (r.Φ '' (core o.R o.z \ core i.R i.z)) ((1+s) • l • G) r.Q
  inner : ∀ z, r.P (movedPoint r.Φ i z) = l • tr.field z A
  annulus₁ : ∀ z, r.Q (movedPoint r.Φ i z) = l • tr.field z B
  annulus₂ : ∀ z, r.Q (movedPoint r.Φ o z) = l • tr.field z C
  tangent₀ : ∀ z, ⟪r.P (movedPoint r.Φ i z),movedNormal r.Φ i z⟫ = 0
  tangent₁ : ∀ z, ⟪r.Q (movedPoint r.Φ i z),movedNormal r.Φ i z⟫ = 0
  tangent₂ : ∀ z, ⟪r.Q (movedPoint r.Φ o z),movedNormal r.Φ o z⟫ = 0
  exterior : ∀ z, (Y + r.h.Y) (movedPoint r.Φ o z) = l • tr.field z E
  tangent₃ : ∀ z, ∃ u, fderiv ℝ (movedPoint r.Φ o) z u = (Y + r.h.Y) (movedPoint r.Φ o z)

theorem finish {v : Values i o j} {w : Knobs K n μ}
    (b : Base i o U V K F G H) (hp : 0 < μ) (pl : 0 < l)
    (away : circle 0 ∉ L) (su : T ⊆ core i.R i.z \ L)
    (po : ∀ a u, 0 < o.R a u)
    (thin : ∀ y ∈ closure (core o.R o.z), infDist y mirrorAxis < 1)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) (inc : K ⊆ core s.R s.z)
    (z : Stress.ZeroPeriod i.toTestFace.map (l • F))
    (cal₁ : ∀ φ, σ * Stress.meridional i.toTestFace.map (l • G) φ = μ*I)
    (cal₂ : ∀ φ, ζ * Stress.meridional o.toTestFace.map (l • G) φ = μ*I)
    (nu : PlasmaAt i o D F G l (-w.1.1))
    (e : Pending v l η T L D F G H w) (zero : v.physical l p q w = 0)
    (vac : VacuumField Ω Y) (sub : K ⊆ Ω) (eq : w.2.val = jet K n Y) :
    ∃ R : Realization i o l μ p q η I σ ζ L T Ω D F Y w.1.1 w.1.2,
      R.Matches K G (v.A (outward i l w)) (v.B (outward i l w))
        (v.C (outward i l w)) (v.D (outward i l w)) := by
  obtain ⟨Φ,mov,r,a,b',c,ha,_,_,_,S,P,Q,_,_,cc,sk,u,t,ti,tj,tk,ai,bi,bo,h⟩ := e.physical
  have sm := e.small mov r
  have ed := edge_inside o b.oo Φ
  have loc := cc.trans (interior_subset.trans (sk.trans interior_subset))
  have inside := loc.trans sub
  have side := ed.trans inside
  have ax : Φ (circle 0) = circle 0 := sm.fixed away
  obtain ⟨A,ma,actual,tan⟩ := extract (image_cell o Φ ax) h (ed.trans loc) vac sub eq
  have small : Boundary i o l μ p q η Φ (l • P) (l • (1+w.1.2) • Q) (Y + A.Y) :=
    boundary hp pl e.room zero (fun y => congrArg (l • ·) (ai y).symm)
      (fun y => congrArg (l • ·) (bi y).symm)
      (fun y => congrArg (l • ·) (bo y).symm) actual
  have raw := three b u t cc vac A l w.1.2
  have stress := b.balance hp p q Φ r Ω _ _ _ inside raw.first raw.middle raw.last
    (fun y => by simp only [Pi.smul_apply,real_inner_smul_left,ti y,mul_zero])
    (fun y => by simp only [Pi.smul_apply,real_inner_smul_left,tj y,mul_zero])
    (fun y => by simp only [Pi.smul_apply,real_inner_smul_left,tk y,mul_zero])
    tan small.inner small.outer
  have unchanged : EqOn Φ id T := fun _ h => sm.fixed (su h).2
  obtain ⟨m₁,m₂,m₃⟩ := normal_periods (s:=w.1.2) b r a b' u t cc z cal₁ cal₂
  have q₀ := moved_zero_charge o b.dom.oo b.oo b.dom.co r vac inside A tan
  have decay := FarAudit.far (Φ.isOpenMap _ b.dom.oo) A ma q₀ s out cp
    (subset_closure.trans (loc.trans inc))
  have vk := vac.mono isOpen_interior (interior_subset.trans sub)
  have z₀ := core_meridian o b.oo (FarAudit.axis_inside o b.oo) b.dom.co po
    (fun y h => tube_domain (thin y h) (le_refl (infDist y mirrorAxis))) vk b.inside
  obtain ⟨np,nq⟩ := nu Φ mov r a b' S P Q cc u t w.1.2
  rw [smul_comm (1+w.1.2) l Q] at nq
  have op := Φ.isOpenMap _ b.dom.oi
  have vp := u.vacuum.mono op (subset_inter (interior_maximal (Subset.refl _) op)
    ((image_mono b.dom.nested).trans (subset_closure.trans cc)))
  have vq := t.vacuum.mono isOpen_interior (subset_inter (Subset.refl _)
    (interior_subset.trans ((image_mono sdiff_subset).trans (subset_closure.trans cc))))
  have dq : ContDiff ℝ 1 Q := t.regular.of_le (by norm_num)
  refine ⟨⟨Φ,l • P,l • (1+w.1.2) • Q,A,sm,e.ctrl,unchanged,
    (fun y h => ⟨y,(su h).1,unchanged h⟩),e.core_bound Φ mov a ha S P cc u,small,raw,ma,
    decay,stress,m₁,m₂,m₃,exterior_period o r vac side (e.ext mov vk z₀) A⟩,?_⟩
  refine ⟨cc.trans (interior_subset.trans sk),ed.trans loc,
    contDiff_const.smul (u.regular.of_le (by norm_num)),
    contDiff_const.smul (contDiff_const.smul dq),vp.smul l,(vq.smul (1+w.1.2)).smul l,
    np,nq,fun y => congrArg (l • ·) (ai y).symm,fun y => congrArg (l • ·) (bi y).symm,
    fun y => congrArg (l • ·) (bo y).symm,?_,?_,?_,actual,tan⟩
  · intro y
    change ⟪(l • P) _,_⟫ = _
    simp only [Pi.smul_apply,real_inner_smul_left,ti,mul_zero]
  · intro y
    change ⟪(l • (1+w.1.2) • Q) _,_⟫ = _
    simp only [Pi.smul_apply,real_inner_smul_left,tj,mul_zero]
  · intro y
    change ⟪(l • (1+w.1.2) • Q) _,_⟫ = _
    simp only [Pi.smul_apply,real_inner_smul_left,tk,mul_zero]

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
