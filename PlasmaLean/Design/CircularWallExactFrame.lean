/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDifference
public import PlasmaLean.Design.CircularWallTranslatedBound
public import PlasmaLean.Design.CircularWallDifferenceBands

/-! # The exact moving frame and pinned coordinates of a difference -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {X Y : ℂ → Angles} {a : Angles} {Ω b M ε e J R : ℝ}

theorem CanonicalData.exact_frame (h : CanonicalData P X Ω b M ε e J R) (ra : RealPair a)
    (eq : ∀ z : ℂ, |z.im| < b → P (X z)+a = X (z+Ω)) :
    ∃ f g, FrameStep (fun x => P x+a) X (moving X (fun _ => 1)) (jac P X)
      f g (torsion P X (fun _ => 1) Ω) Ω b 0 := by
  let Q := fun x => P x+a
  have bd : ∀ z : ℂ, |z.im| < b → ‖residual Q X Ω z‖ ≤ 0 :=
    fun z hz => by simp [residual,Q,eq z hz]
  have hq := h.add_translation ra bd
  have j : jac Q X = jac P X := by funext t; unfold jac Q; rw [fderiv_add_const]
  unfold Q at j
  have tEq : torsion (fun x => P x+a) X (fun _ => 1) Ω = torsion P X (fun _ => 1) Ω := by
    funext t
    unfold torsion
    rw [j]
  let F := forcing Q X (fun _ => 1) Ω
  have loc (z : ℂ) (hz : |z.im| < b) : ∃ t : ℝ, |z.im| < t ∧
      FrameStep Q X (moving X (fun _ => 1)) (jac P X) (fun w => (F w).1)
        (fun w => (F w).2) (torsion P X (fun _ => 1) Ω) Ω t 0 := by
    obtain ⟨σ,p,l⟩ := exists_between (lt_min one_pos (half_pos (sub_pos.mpr hz)))
    obtain ⟨u,r⟩ := lt_min_iff.mp l
    refine ⟨b-2*σ,by linarith,?_⟩
    simpa only [F,Q,tEq,j,zero_mul,zero_div] using hq.frame p u.le bd
  refine ⟨fun w => (F w).1,fun w => (F w).2,?_⟩
  constructor <;> intro z hz <;> obtain ⟨t,ht,fr⟩ := loc z hz
  · exact fr.defect z ht
  · exact fr.first z ht
  · exact fr.second z ht

theorem CanonicalData.based_difference (h : CanonicalData P X Ω b M ε e J R)
    (hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ Y z)
    (per : Periods P Y (fun _ => 1)) (pin : Y 0 = X 0) :
    Based b (fun z => (deltaFrame X Y z).2) ∧ Based b (fun z => (deltaFrame X Y z).1) := by
  have diff (z : ℂ) (hz : |z.im| < b) : DifferentiableAt ℂ (deltaFrame X Y) z := by
    have d := h.deriv_hol hz
    have v := (hol z hz).sub (h.hol z hz)
    have t := v.fst.div d.fst (h.regular z hz)
    exact t.prodMk (((v.snd.sub (t.mul d.snd)).mul d.fst).div_const 1)
  have period (z : ℂ) : deltaFrame X Y (z+2*π) = deltaFrame X Y z := by
    unfold deltaFrame
    rw [h.periods.tangent_per,per.curve,h.periods.curve,add_sub_add_right_eq_sub]
  exact ⟨⟨fun z hz => (diff z hz).snd,fun z => congrArg Prod.snd (period z),
    by simp [deltaFrame,pin,components]⟩,
    ⟨fun z hz => (diff z hz).fst,fun z => congrArg Prod.fst (period z),
    by simp [deltaFrame,pin,components]⟩⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
