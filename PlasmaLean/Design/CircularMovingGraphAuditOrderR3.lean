/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixDisjoint
public import PlasmaLean.Design.CircularRigidPhase
public import PlasmaLean.Theory.Contract.IrrationalSection

/-! # Order and uniqueness of irrational invariant graphs in a closed twist band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.OrderAudit
open Set Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract

variable {lo hi : ℝ → ℝ} {P : Plane → Plane} {X Y : ℝ → Plane} {ω Ω σ : ℝ}

/-- Closed band in lifted angle and transverse coordinates. -/
def strip (lo hi : ℝ → ℝ) : Set Plane := {z | z.2 ∈ Icc (lo z.1) (hi z.1)}

/-- A lift with either twist orientation. The strict derivative sign is
needed only on the interiors of the vertical fibres. -/
structure Twist (lo hi : ℝ → ℝ) (P : Plane → Plane) (σ : ℝ) : Prop where
  low : Continuous lo
  high : Continuous hi
  low_period : Function.Periodic lo (2*π)
  high_period : Function.Periodic hi (2*π)
  smooth : ContDiffOn ℝ 1 P (strip lo hi)
  lift : ∀ z ∈ strip lo hi, P (z + (2*π,0)) = P z + (2*π,0)
  orientation : σ = 1 ∨ σ = -1
  twist : ∀ θ, ∀ y ∈ Ioo (lo θ) (hi θ), 0 < σ * deriv (fun u => (P (θ,u)).1) y

/-- Oriented invariant curve with its actual real translation, including
the winding integer. -/
structure Curve (lo hi : ℝ → ℝ) (P : Plane → Plane) (X : ℝ → Plane) (ω : ℝ) : Prop where
  smooth : ContDiff ℝ 1 X
  degree : ∀ t, X (t+2*π) = X t + (2*π,0)
  increasing : ∀ t, 0 < deriv (fun s => (X s).1) t
  inside : ∀ t, X t ∈ strip lo hi
  invariant : ∀ t, P (X t) = X (t+ω)
  irrational : Irrational (ω/(2*π))

/-- Intersection on the cylinder allows distinct representatives. -/
def Meets (X Y : ℝ → Plane) : Prop :=
  ∃ t u : ℝ, ∃ k : ℤ, Y u = X t + k • ((2*π,0) : Plane)

/-- The second graph is strictly higher at every common lifted angle. -/
def Above (X Y : ℝ → Plane) : Prop :=
  ∀ t u, (X t).1 = (Y u).1 → (X t).2 < (Y u).2

theorem Curve.turns (x : Curve lo hi P X ω) (t : ℝ) (k : ℤ) :
    X (t+k • (2*π)) = X t + k • ((2*π,0) : Plane) := by
  have per : Function.Periodic (fun a => X a - (a,0)) (2*π) := by
    intro a
    simp only [x.degree,show ((a+2*π,0) : Plane) = (a,0) + (2*π,0) by simp,
      add_sub_add_right_eq_sub]
  have e := per.zsmul k t
  change X _ - (t+k • (2*π),0) = X t - (t,0) at e
  rw [show ((t+k • (2*π),0) : Plane) = (t,0) + k • ((2*π,0) : Plane) by ext <;> simp] at e
  exact sub_left_inj.mp (e.trans (add_sub_add_right_eq_sub (X t) (t,0) (k • ((2*π,0):Plane))).symm)

theorem Curve.meets_iff (x : Curve lo hi P X ω) :
    Meets X Y ↔ (range X ∩ range Y).Nonempty := by
  constructor
  · rintro ⟨t,u,k,e⟩
    exact ⟨_,⟨_,(x.turns t k).trans e.symm⟩,u,rfl⟩
  · rintro ⟨_,⟨t,rfl⟩,u,e⟩
    exact ⟨t,u,0,by simpa using e⟩

/-- A single common point determines the real rotation and the phase.
One irrational orbit suffices once disjointness gives equality of shifts. -/
theorem meeting (x : Curve lo hi P X ω) (y : Curve lo hi P Y Ω) (m : Meets X Y) :
    Ω = ω ∧ ∃ c : ℝ, ∀ t, Y t = X (t+c) := by
  obtain ⟨_,⟨a,rfl⟩,b,e⟩ := x.meets_iff.mp m
  have eq : Ω = ω := by
    by_contra ne
    exact Set.disjoint_left.mp
      (disjoint_lifts x.smooth.continuous y.smooth.continuous x.degree y.degree
        x.invariant y.invariant ne) (mem_range_self a) ⟨b,e⟩
  subst Ω
  let c := a-b
  let d := fun u => Y u - X (u+c)
  have per : Function.Periodic d (2*π) := by
    intro u
    simp only [d,add_right_comm u (2*π) c,y.degree,x.degree,add_sub_add_right_eq_sub]
  have cd : Continuous d := y.smooth.continuous.sub
    (x.smooth.continuous.comp (continuous_id.add continuous_const))
  have start : d b ∈ ({0} : Set Plane) := by
    exact sub_eq_zero.mpr (by rwa [show b+c = a by unfold c; ring])
  have step (u) (h : d u ∈ ({0} : Set Plane)) : d (u+2*π*(ω/(2*π))) ∈ ({0} : Set Plane) := by
    rw [mul_div_cancel₀ ω two_pi_pos.ne']
    apply sub_eq_zero.mpr
    rw [add_right_comm u ω c,← y.invariant,← x.invariant,sub_eq_zero.mp h]
  exact ⟨rfl,c,fun t => sub_eq_zero.mp
    (periodic_mem_closed_of_irrational_return cd per isClosed_singleton x.irrational start step t)⟩

/-- The signed angle output is increasing on each entire closed fibre. -/
theorem Twist.vertical (h : Twist lo hi P σ) (θ : ℝ) :
    StrictMonoOn (fun u => σ * (P (θ,u)).1) (Icc (lo θ) (hi θ)) := by
  have cp : ContinuousOn (fun u => P (θ,u)) (Icc (lo θ) (hi θ)) :=
    h.smooth.continuousOn.comp (f := fun u => (θ,u)) (by fun_prop) (fun _ hu => hu)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul cp.fst)
  intro u hu
  rw [interior_Icc] at hu
  have du := h.twist θ u hu
  have df := differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul du.ne')
  change 0 < deriv (fun y => σ * (P (θ,y)).1) u
  rw [(df.hasDerivAt.const_mul σ).deriv]
  exact du

/-- Compare two graph heights at a common angle whose two parameters
are still aligned after translation by the first rotation. -/
theorem Twist.compare (h : Twist lo hi P σ)
    (x : Curve lo hi P X ω) (y : Curve lo hi P Y Ω) :
    ∃ a b, (X a).1 = (Y b).1 ∧
      ((X a).2 < (Y b).2 ↔ σ*ω < σ*Ω) ∧ (ω = Ω → X a = Y b) := by
  have sy := strictMono_of_deriv_pos y.increasing
  obtain ⟨a,b,eq,step⟩ := phase_coincides x.smooth.continuous.fst y.smooth.continuous.fst sy
    (fun u => congrArg Prod.fst (x.degree u)) (fun u => congrArg Prod.fst (y.degree u)) ω
  change (X a).1 = (Y b).1 at eq
  change (X (a+ω)).1 = (Y (b+ω)).1 at step
  have hx : (X a).2 ∈ Icc (lo (X a).1) (hi (X a).1) := x.inside a
  have hy : (Y b).2 ∈ Icc (lo (X a).1) (hi (X a).1) := by rw [eq]; exact y.inside b
  let f := fun u => σ * (P ((X a).1,u)).1
  have left : f (X a).2 = σ * (Y (b+ω)).1 := by
    unfold f
    rw [Prod.mk.eta,x.invariant,step]
  have right : f (Y b).2 = σ * (Y (b+Ω)).1 := by
    unfold f
    rw [eq,Prod.mk.eta,y.invariant]
  have mono := h.vertical (X a).1
  refine ⟨a,b,eq,?_,fun w => Prod.ext eq (mono.injOn hx hy ?_)⟩
  · rw [← mono.lt_iff_lt hx hy]
    change f (X a).2 < f (Y b).2 ↔ _
    rw [left,right]
    rcases h.orientation with pos|neg
    · simp only [pos,one_mul]
      exact sy.lt_iff_lt.trans (add_lt_add_iff_left b)
    · simp only [neg,neg_one_mul,neg_lt_neg_iff]
      exact sy.lt_iff_lt.trans (add_lt_add_iff_left b)
  · rw [w] at left
    exact left.trans right.symm

/-- At equal rotation the phase comparison itself yields an intersection. -/
theorem Twist.unique (h : Twist lo hi P σ)
    (x : Curve lo hi P X ω) (y : Curve lo hi P Y ω) :
    ∃ c : ℝ, ∀ t, Y t = X (t+c) := by
  obtain ⟨a,b,_,_,hit⟩ := h.compare x y
  exact (meeting x y (x.meets_iff.mpr ⟨_,⟨a,rfl⟩,b,(hit rfl).symm⟩)).2

/-- The first component gives a global increasing coordinate on the graph. -/
def Curve.angle (x : Curve lo hi P X ω) : ℝ ≃o ℝ :=
  (strictMono_of_deriv_pos x.increasing).orderIsoOfSurjective _
    (degree_one two_pi_pos x.smooth.continuous.fst
      (fun t => congrArg Prod.fst (x.degree t)))

/-- The graph function in the physical angle. -/
def Curve.height (x : Curve lo hi P X ω) (θ : ℝ) : ℝ := (X (x.angle.symm θ)).2

theorem Curve.height_apply (x : Curve lo hi P X ω) (t : ℝ) :
    x.height (X t).1 = (X t).2 := by
  change (X (x.angle.symm (x.angle t))).2 = _
  rw [x.angle.symm_apply_apply]

theorem Curve.periodic (x : Curve lo hi P X ω) :
    Function.Periodic x.height (2*π) := by
  intro θ
  obtain ⟨t,rfl⟩ := x.angle.surjective θ
  change x.height ((X t).1 + 2*π) = x.height (X t).1
  have eq : (X (t+2*π)).1 = (X t).1 + 2*π := congrArg Prod.fst (x.degree t)
  rw [← eq,x.height_apply,x.height_apply,x.degree]
  simp

theorem above_iff (x : Curve lo hi P X ω) (y : Curve lo hi P Y Ω) :
    Above X Y ↔ ∀ θ, x.height θ < y.height θ := by
  refine ⟨fun h θ => h _ _ ((x.angle.apply_symm_apply θ).trans
    (y.angle.apply_symm_apply θ).symm),?_⟩
  intro h a b eq
  rw [← x.height_apply,← y.height_apply,eq]
  exact h _

/-- The sign comparison is equivalent to strict graph order. This covers
both transverse orientations without changing the real translations. -/
theorem signed_order (h : Twist lo hi P σ)
    (x : Curve lo hi P X ω) (y : Curve lo hi P Y Ω) :
    Above X Y ↔ σ*ω < σ*Ω := by
  obtain ⟨a,b,ab,cmp,_⟩ := h.compare x y
  refine ⟨fun high => cmp.mp (high a b ab),?_⟩
  intro lt s t eq
  let d := fun z => y.height z - x.height z
  have cd : Continuous d := (y.smooth.continuous.snd.comp y.angle.symm.continuous).sub
    (x.smooth.continuous.snd.comp x.angle.symm.continuous)
  have ev : ∀ u v, (X u).1 = (Y v).1 → d (X u).1 = (Y v).2 - (X u).2 := by
    intro u v e
    unfold d
    rw [x.height_apply,e,y.height_apply]
  have pos : 0 < d (X a).1 := by rw [ev a b ab]; exact sub_pos.mpr (cmp.mpr lt)
  by_contra! bad
  have small : d (X s).1 ≤ 0 := by rw [ev s t eq]; exact sub_nonpos.mpr bad
  obtain ⟨z,zero⟩ := intermediate_value_univ _ _ cd (mem_Icc.mpr ⟨small,pos.le⟩)
  have hit : Y (y.angle.symm z) = X (x.angle.symm z) := Prod.ext
    ((y.angle.apply_symm_apply z).trans (x.angle.apply_symm_apply z).symm) (sub_eq_zero.mp zero)
  have rot := (meeting x y (x.meets_iff.mpr ⟨_,⟨_,rfl⟩,_,hit⟩)).1
  exact lt.ne (congrArg (σ * ·) rot.symm)

/-- The two claims of the invariant graph lemma for positive twist.
The meeting hypothesis is on the cylinder and the frequencies agree in ℝ. -/
theorem order (h : Twist lo hi P 1) (x : Curve lo hi P X ω) (y : Curve lo hi P Y Ω) :
    (Meets X Y → Ω = ω ∧ ∃ c : ℝ, ∀ t, Y t = X (t+c)) ∧
    (Above X Y → ω < Ω) :=
  ⟨meeting x y,fun ht => by simpa only [one_mul] using (signed_order h x y).mp ht⟩

/-- In the slope convention of the suspension, positive twist reverses
the slope ordering. The winding integer is shared by both curves. -/
theorem slope_order {m : ℤ} {a b : ℝ} (h : Twist lo hi P σ)
    (x : Curve lo hi P X (2*π*(m-a))) (y : Curve lo hi P Y (2*π*(m-b))) :
    (∀ θ, x.height θ < y.height θ) ↔ σ*b < σ*a := by
  rw [← above_iff x y,signed_order h x y]
  rw [mul_left_comm σ (2*π),mul_left_comm σ (2*π),
    mul_lt_mul_iff_right₀ two_pi_pos,mul_sub,mul_sub]
  exact sub_lt_sub_iff_left _

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.OrderAudit
