/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTorusFlow

/-! # Positive smooth conversion from toroidal angle to magnetic flow time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

def torusClock (p : Poly) (Y : ℝ → ℝ → Plane) (q : ℝ × ℝ) : ℝ :=
  (1+(Y q.1 q.2).1) / angular q.2 (field p (q.2,Y q.1 q.2))

def torusPoint (Y : ℝ → ℝ → Plane) (q : ℝ × ℝ) : Euclid3 :=
  position q.2 (Y q.1 q.2).1 (Y q.1 q.2).2

variable {p : Poly} {Y : ℝ → ℝ → Plane} {ι : ℝ}

theorem torusClock_pos (pr : ∀ x φ, 0 < 1+(Y x φ).1)
    (ha : ∀ x φ, 0 < angular φ (field p (φ,Y x φ))) (q : ℝ × ℝ) :
    0 < torusClock p Y q := div_pos (pr _ _) (ha _ _)

private theorem target_smooth_at {x : Euclid3} (hx : x ∈ domain) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (target p) x := by
  have hr : ContDiff ℝ n r2 := by unfold r2; fun_prop
  have hw : ContDiffAt ℝ n winv x := hr.contDiffAt.inv (show 0 < r2 x from hx).ne'
  have cx (i : Fin 3) : ContDiffAt ℝ n (fun y : Euclid3 => y i) x :=
    (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).contDiff.contDiffAt
  have ht : ContDiffAt ℝ n toroidal x := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact (cx 1).neg.mul hw
    · exact (cx 0).mul hw
    · exact contDiffAt_const
  exact (contDiffAt_const.smul ht).add (field_regular p n).contDiffAt

theorem torusPoint_smooth {n : WithTop ℕ∞} (cy : ContDiff ℝ n (Function.uncurry Y)) :
    ContDiff ℝ n (torusPoint Y) := by
  change ContDiff ℝ n (fun q : ℝ × ℝ => Y q.1 q.2) at cy
  unfold torusPoint position circle
  fun_prop

theorem torusClock_smooth (cy : ContDiff ℝ 17 (Function.uncurry Y))
    (pr : ∀ x φ, 0 < 1+(Y x φ).1)
    (ha : ∀ x φ, 0 < angular φ (field p (φ,Y x φ))) :
    ContDiff ℝ 17 (torusClock p Y) := by
  have ct : ContDiff ℝ 17 (target p ∘ torusPoint Y) := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    have hm : torusPoint Y q ∈ domain := position_mem _ _ _ (pr _ _)
    exact (target_smooth_at hm _).comp q (torusPoint_smooth cy).contDiffAt
  have co (i : Fin 3) := (contDiff_piLp 2).mp ct i
  have c : ContDiff ℝ 17 (fun q : ℝ × ℝ => cos q.2) := by fun_prop
  have s : ContDiff ℝ 17 (fun q : ℝ × ℝ => sin q.2) := by fun_prop
  have he := (s.neg.mul (co 0)).add (c.mul (co 1))
  exact (contDiff_const.add cy.fst).div he (fun q => (ha q.1 q.2).ne')

theorem torusPoint_deriv (ha : ∀ x φ, 0 < angular φ (field p (φ,Y x φ)))
    (dy : ∀ x φ, HasDerivAt (fun t => Y (x+t*ι) (φ+t)) (speed p φ (Y x φ)) 0)
    (x φ : ℝ) :
    HasDerivAt (fun t => torusPoint Y (x+t*ι,φ+t))
      (torusClock p Y (x,φ) • target p (torusPoint Y (x,φ))) 0 := by
  let V := fun t => Y (x+t*ι) (φ+t)
  have e : V 0 = Y x φ := by simp [V]
  have d : HasDerivAt V (speed p φ (Y x φ)) 0 := dy x φ
  have dx : HasDerivAt (fun t => (V t).1) (speed p φ (Y x φ)).1 0 := d.fst
  have dz : HasDerivAt (fun t => (V t).2) (speed p φ (Y x φ)).2 0 := d.snd
  have dc : HasDerivAt (fun t => circle (φ+t)) (tangent φ) 0 := by
    simpa only [add_zero,one_smul] using!
      (circle_deriv (φ+0)).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_add φ)
  have D := (((dx.const_add 1).fun_smul dc).fun_add (dz.smul_const (coordVec 2)))
  have da : HasDerivAt (fun t => position (φ+t) (V t).1 (V t).2) (arc p (φ,Y x φ)) 0 := by
    simpa only [e,add_zero] using! D
  rw [PhaseData.arc_parallel (ha x φ)] at da
  exact da

end PlasmaLean.Circular.Construction.Flow
