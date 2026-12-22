/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallWindowContinuous

/-! # Construction of the translated family for a canonical return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist CoilControl

variable {P : Angles → Angles} {α η ζ H M ε s b σ J R d : ℝ}

def WallHit (P : Angles → Angles) (F : Plane → Plane) (α η H b σ d : ℝ) :=
  ∀ β ∈ wallFrequencies α η H, ∀ r ∈ Ioc 0 H, ∀ X v,
    WallTrial P (flatLaunch r) X v (2*π*β) (wallWidth b σ) d 0 →
    ∃ t s : ℝ, F ((X t).1.re,(X t).2.re) = ((X s).1.re,(X s).2.re)

theorem wall_translations (pe : 0 < η) (pz : 0 < ζ) (ha : α ∈ retained ζ 3)
    (hm : 2 ≤ M) (he : 0 ≤ ε) (sm : ε ≤ 1/4) (ps : 0 < s) (us : s ≤ 1)
    (small : M*pinCost ε (min η ζ/2) s ≤ 1/4) :
    ∃ K L : ℝ, 1 ≤ K ∧ 1 ≤ L ∧ ∀ {P : Angles → Angles} {H b σ J R d : ℝ},
      WallBand P α η H M ε s b σ J R d → H ≤ R → 2*π*H ≤ d →
      wallMove M L*J*(3*d) ≤ σ^42/2^44 →
      let e := (M+J*R+1)*H+M*(2*π*H)
      wallError M K J*e ≤ σ^42/2^44 → wallMove M K*e ≤ d*σ^22/2 →
      ∀ {F : Plane → Plane}, (∀ x, P (embedPoint x) = embedPoint (F x)) →
        WallHit P F α η H b σ d →
        ∃ W : WallTranslations F α η H H, ∀ β ∈ wallFrequencies α η H, ∀ r ∈ Icc 0 H,
          ∃ X v, WallTrial P (flatLaunch r) X v (2*π*β) (wallWidth b σ) d 0 ∧
          (∀ t : ℝ, W.X β r t = (X t).1.re ∧ W.Y β r t = (X t).2.re) ∧
          W.c β r = -v.1.re/(2*π) ∧ W.u β r = -v.2.re := by
  obtain ⟨K,hk,solve⟩ := wall_window pe pz ha hm he sm ps us small
  obtain ⟨L,hl,cont⟩ := wall_window_continuous pe pz ha hm he sm ps us small
  refine ⟨K,L,hk,hl,?_⟩
  intro P H b σ J R d h hr hd tiny e err mv F agree hit
  obtain ⟨X,v,sol⟩ := solve h hr hd err mv
  let c := fun q => -(v q).1.re/(2*π)
  have cv := cont h tiny X v (fun q mq => (sol q mq).1)
  have cc : ContinuousOn c (wallWindow α η H) :=
    (Complex.continuous_re.comp_continuousOn cv.fst).neg.div_const _
  have hp := h.hp
  have rad (β) (m : β ∈ wallFrequencies α η H) :
      ContinuousOn (fun r => c (β,r)) (Icc 0 H) :=
    cc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hr => ⟨m,hr⟩)
  have fr : ContinuousOn (fun β => c (β,H)) (wallFrequencies α η H) :=
    cc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ m => ⟨m,hp.le,le_rfl⟩)
  have pw : 0 < wallWidth b σ := by unfold wallWidth; linarith [h.ps,h.ls,h.p]
  refine ⟨⟨fun β r => c (β,r),fun β r => -(v (β,r)).2.re,
    fun β r t => (X (β,r) t).1.re,fun β r t => (X (β,r) t).2.re,
    fun β m => (sol (β,0) ⟨m,le_rfl,hp.le⟩).2 rfl,rad,fr α (mem_insert _ _),?_⟩,?_⟩
  · intro β m r nr
    have tr := (sol (β,r) ⟨m,nr.1.le,nr.2⟩).1
    obtain ⟨inj,cy,per,pin,eq⟩ := tr.real_graph pw h.cap agree
    exact ⟨inj,cy,per,pin,eq,hit β m r nr _ _ tr⟩
  · intro β m r nr
    exact ⟨_,_,(sol (β,r) ⟨m,nr⟩).1,fun _ => ⟨rfl,rfl⟩,rfl,rfl⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
