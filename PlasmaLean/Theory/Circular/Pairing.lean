/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Response
public import PlasmaLean.Theory.Circular.Fubini

/-! # Quadratic response from the driven equation for a cubic control -/
@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Control
open Set Real Rotation MeasureTheory

/-- The source term in normalized coordinates for a given physical
displacement at angle s. -/
def normalizedForce (p : Program) (s x y t : ℝ) : ℝ × ℝ :=
  let L := low s t
  let F := force (p.amp false t) (p.amp true t) (L.a*x + L.b*y) (L.c*x + L.d*y)
  (F.1/√(2 - cos t), F.2/√(2 - cos t))

private theorem amp_cont (p : Program) (i : Bool) : Continuous (fun t => p.amp i t) := by
  induction p with
  | zero => simp only [Program.amp]; fun_prop
  | atom => simp only [Program.amp]; fun_prop
  | plus _ _ hp hq => exact hp.add hq
  | scale _ _ hp => exact continuous_const.mul hp

private def atDirection (x y : ℝ) : Quad →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => form q x y
      map_add' := by intros; simp [form]; ring
      map_smul' := by intros; simp [form]; ring }


/-- Continuity of the full normalized source, including both turning points. -/
theorem normalizedForce_cont (p : Program) (s x y : ℝ) : Continuous (normalizedForce p s x y) := by
  have scale : Continuous (fun t => √(2 - cos s) / √(2 - cos t)) :=
    continuous_const.div (by fun_prop) fun t => (strength t).ne'
  have ha : Continuous (fun t => (low s t).a) := by
    simp only [low,physical,scaled,transfer,X,u,v]
    exact scale.mul (by fun_prop)
  have hb : Continuous (fun t => (low s t).b) := by
    simp only [low,physical,scaled,transfer,X,u,v]
    exact scale.mul (by fun_prop)
  have hc : Continuous (fun t => (low s t).c) := by
    simp only [low,physical,scaled,transfer,Y,u,v]
    exact scale.mul (by fun_prop)
  have hd : Continuous (fun t => (low s t).d) := by
    simp only [low,physical,scaled,transfer,Y,u,v]
    exact scale.mul (by fun_prop)
  have hf := amp_cont p false
  have hg := amp_cont p true
  change Continuous (fun t => normalizedForce p s x y t)
  simp only [normalizedForce,force]
  apply Continuous.prodMk <;> exact Continuous.div (by fun_prop) (by fun_prop)
    (fun t => (strength t).ne')

/-- Evaluation of the quadratic correction equals the single integral
of the two adjoint components against the normalized cubic forcing. -/
theorem quadratic_pairing {θ : ℝ} (ht : θ ∈ Ioo 0 π) (s x y : ℝ) (p : Program) :
    form (quadratic θ s p) x y =
      ∫ t in -θ..θ, adjoint θ t * (normalizedForce p s x y t).1 +
        adjointQ θ t * (normalizedForce p s x y t).2 := by
  let k := fun t => cubic (low s) (row θ) (p.amp false t) (p.amp true t) t
  have hk : ContinuousOn k (Icc (-θ) θ) := by
    refine (((amp_cont p false).continuousOn.smul (regular ht s 1 0).1).add
      ((amp_cont p true).continuousOn.smul (regular ht s 0 1).1)).congr ?_
    intro t _
    ext <;> simp [k,cubic,Frame.pull] <;> ring
  have ik := hk.integrableOn_compact (μ := volume) isCompact_Icc
  rw [quadratic_eq ht, intervalIntegral.integral_of_le (by linarith [ht.1]),
    ← integral_Icc_eq_integral_Ioc]
  change atDirection x y (∫ t in Icc (-θ) θ, k t) = _
  rw [← (atDirection x y).integral_comp_comm ik]
  apply integral_congr_ae
  filter_upwards with t
  change form (k t) x y = _
  unfold k
  rw [form_cubic]
  simp only [normalizedForce,row]
  ring

/-- The integral quadratic correction is the radial response of any
zero-launch solution driven by the cubic program. -/
theorem quadratic_driven {θ : ℝ} (ht : θ ∈ Ioo 0 π)
    (hz : response 3 (5/2) omega 2 θ 1 0 = 0)
    (s x y : ℝ) (p : Program) {X₀ Y₀ : ℝ → ℝ}
    (h : ∀ t ∈ Icc (-θ) θ, Driven X₀ Y₀
      (fun z => (normalizedForce p s x y z).1) (fun z => (normalizedForce p s x y z).2) t)
    (hx : X₀ 0 = 0) (hy : Y₀ 0 = 0) :
    form (quadratic θ s p) x y = ∫ t in -θ..θ, weight 2 θ t * X₀ t := by
  have hc := normalizedForce_cont p s x y
  rw [quadratic_pairing ht]
  exact (driven_adjoint ht hz hc.fst.continuousOn hc.snd.continuousOn h hx hy).symm


local notation "x₁" => X 3 (5/2) omega 1 0
local notation "x₂" => X 3 (5/2) omega 0 1
local notation "y₁" => Y 3 (5/2) omega 1 0
local notation "y₂" => Y 3 (5/2) omega 0 1

/-- First component of the zero-launch variation-of-constants solution. -/
def drivenX (P Q : ℝ → ℝ) (t : ℝ) :=
  x₁ t * (∫ z in 0..t, y₂ z * P z - x₂ z * Q z) +
  x₂ t * (∫ z in 0..t, x₁ z * Q z - y₁ z * P z)

/-- Second component of the zero-launch variation-of-constants solution. -/
def drivenY (P Q : ℝ → ℝ) (t : ℝ) :=
  y₁ t * (∫ z in 0..t, y₂ z * P z - x₂ z * Q z) +
  y₂ t * (∫ z in 0..t, x₁ z * Q z - y₁ z * P z)

/-- The explicit solution solves the driven equation globally. -/
theorem driven_formula {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    drivenX P Q 0 = 0 ∧ drivenY P Q 0 = 0 ∧ ∀ t, Driven (drivenX P Q) (drivenY P Q) P Q t := by
  let f := fun t => y₂ t * P t - x₂ t * Q t
  let g := fun t => x₁ t * Q t - y₁ t * P t
  let F := fun t => ∫ z in 0..t, f z
  let G := fun t => ∫ z in 0..t, g z
  have cy (a b : ℝ) : Continuous (Y 3 (5/2) omega a b) := by
    unfold Y u v
    fun_prop
  have cf : Continuous f := ((cy 0 1).mul hP).sub ((continuous_X ..).mul hQ)
  have cg : Continuous g := ((continuous_X ..).mul hQ).sub ((cy 1 0).mul hP)
  unfold drivenX drivenY
  refine ⟨by simp,by simp,?_⟩
  intro t
  have dF : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable ..)
      cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have dG : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable ..)
      cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have hw := irrational_omega.ne_zero
  have det := determinant hw omega_sq t
  obtain ⟨dx,dy⟩ := fundamental hw omega_sq 1 0 t
  obtain ⟨du,dv⟩ := fundamental hw omega_sq 0 1 t
  constructor
  · convert (dx.mul dF).add (du.mul dG) using 1
    unfold f g
    linear_combination -P t * det
  · convert (dy.mul dF).add (dv.mul dG) using 1
    unfold f g
    linear_combination -Q t * det


/-- Variation of constants provides a global solution for each continuous
source in the rotating linearized equation. -/
theorem driven_exists {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    ∃ X₀ Y₀ : ℝ → ℝ, X₀ 0 = 0 ∧ Y₀ 0 = 0 ∧ ∀ t, Driven X₀ Y₀ P Q t := by
  exact ⟨_,_,driven_formula hP hQ⟩

/-- Every cubic program admits a zero-launch forced solution realizing
its quadratic form in any chosen direction at the cancellation angle. -/
theorem quadratic_realized {θ : ℝ} (ht : θ ∈ Ioo 0 π)
    (hz : response 3 (5/2) omega 2 θ 1 0 = 0)
    (s x y : ℝ) (p : Program) :
    ∃ X₀ Y₀ : ℝ → ℝ, X₀ 0 = 0 ∧ Y₀ 0 = 0 ∧
      (∀ t, Driven X₀ Y₀ (fun z => (normalizedForce p s x y z).1)
        (fun z => (normalizedForce p s x y z).2) t) ∧
      form (quadratic θ s p) x y = ∫ t in -θ..θ, weight 2 θ t * X₀ t := by
  have hc := normalizedForce_cont p s x y
  obtain ⟨X₀,Y₀,hx,hy,h⟩ := driven_exists hc.fst hc.snd
  exact ⟨X₀,Y₀,hx,hy,h,quadratic_driven ht hz s x y p (fun t _ => h t) hx hy⟩

end PlasmaLean.Circular.Control
