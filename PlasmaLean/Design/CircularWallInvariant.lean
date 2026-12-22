/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFamily

/-! # An exterior invariant curve for a canonical intersection map -/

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

theorem wall_invariant (pz : 0 < ζ) (ha : α ∈ retained ζ 3) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {M ε s : ℝ}, 2 ≤ M → 0 ≤ ε → ε ≤ 1/4 → 0 < s → s ≤ 1 →
    M*pinCost ε (min η ζ/2) s ≤ 1/4 →
    ∃ K L : ℝ, 1 ≤ K ∧ 1 ≤ L ∧ ∀ {P : Angles → Angles} {H b σ J R d : ℝ},
      WallBand P α η H M ε s b σ J R d → H ≤ R → 2*π*H ≤ d →
      wallMove M L*J*(3*d) ≤ σ^42/2^44 →
      let e := (M+J*R+1)*H+M*(2*π*H)
      wallError M K J*e ≤ σ^42/2^44 → wallMove M K*e ≤ d*σ^22/2 →
      ∀ {F : Plane → Plane}, (∀ x, P (embedPoint x) = embedPoint (F x)) →
        WallHit P F α η H b σ d →
        ∃ β ∈ wallFrequencies α η H, Irrational β ∧ ∃ r ∈ Ioc 0 H,
          ∃ X, WallTrial P (flatLaunch r) X 0 (2*π*β) (wallWidth b σ) d 0 ∧
            (∀ z : ℂ, |z.im| < wallWidth b σ → P (X z) = X (z+((2*π*β:ℝ):ℂ))) ∧
            ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, m ≤ (X t).2.re := by
  obtain ⟨η,pe,le,pick⟩ := wall_selection pz ha
  refine ⟨η,pe,le,?_⟩
  intro M ε s hm he sm ps us small
  obtain ⟨K,L,hk,hl,fam⟩ := wall_translations pe pz ha hm he sm ps us small
  refine ⟨K,L,hk,hl,?_⟩
  intro P H b σ J R d h hr hd tiny e err mv F agree hit
  obtain ⟨W,sol⟩ := fam h hr hd tiny err mv agree hit
  have center (x : ℝ) : (F (x,0)).2 = 0 := by
    have eq := congrArg (fun y : Angles => y.2.re) (agree (x,0)).symm
    have pb : 0 < wallWidth b σ+6*σ := by unfold wallWidth; linarith [h.p,h.ps,h.ls]
    simpa [embedPoint,h.eq x (by simpa using pb)] using eq
  obtain ⟨β,m,ib,r,nr,z⟩ := pick H H h.hp h.hp W.c W.start W.radial W.freq
  obtain ⟨inj,cy,per,pin,eq,t,u,meet⟩ := W.curve β m r nr
  simp only [z,mul_zero,add_zero] at eq
  rw [eq,Prod.mk.injEq] at meet
  have val := meet.2
  rw [inj meet.1] at val
  have zero := add_left_cancel (val.trans (add_zero _).symm)
  simp only [zero,add_zero] at eq
  obtain ⟨X,v,tr,atX,cv,uv⟩ := sol β m r ⟨nr.1.le,nr.2⟩
  have vz : v = 0 := by
    rw [cv] at z
    rw [uv] at zero
    have zz := (div_eq_zero_iff.mp z).resolve_right two_pi_pos.ne'
    apply Prod.ext <;> apply Complex.ext <;> simp [tr.vr.1,tr.vr.2,neg_eq_zero.mp zz,neg_eq_zero.mp zero]
  subst v
  refine ⟨β,m,ib,r,nr,X,tr,fun z hz => by simpa using tr.exact_return hz,?_⟩
  have step (t : ℝ) (ht : W.Y β r t = 0) : W.Y β r (t+2*π*β) = 0 := by
    have j := congrArg Prod.snd (eq t).symm
    rw [ht,center] at j
    exact j
  obtain ⟨a,pa,pos⟩ := graph_side cy per ib (by rw [pin]; exact nr.1) step
  exact ⟨a,pa,fun t => (pos t).trans_eq (atX t).2⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
