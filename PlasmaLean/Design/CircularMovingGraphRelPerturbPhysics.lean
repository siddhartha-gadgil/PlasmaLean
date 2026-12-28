/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbLaunch

/-! # Particle, current, kinetic-energy and pressure moments at the launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

open scoped RealInnerProductSpace

namespace Moments

variable {f g : Phase → ℝ} (a : Moments f g) (x : Space) (i : Fin 6)

def Identical (f g : Phase → ℝ) (x : Space) (i : Fin 6) (W : Space → ℝ) : Prop :=
  (∫ p, g (x,i,p) * W p) = ∫ p, f (x,i,p) * W p

include a

theorem linear_combination {W : Fin 3 → Space → ℝ} (c : ∀ j, Continuous (W j))
    (h : ∀ j, Identical f g x i (W j)) (b : Space) :
    Identical f g x i (fun p => ∑ j, W j p * b j) := by
  have k (j) := (a x i).2 (fun p => W j p * b j) ((c j).mul continuous_const)
  unfold Identical
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => (k j).2),
    integral_finsetSum _ (fun j _ => (k j).1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [← mul_assoc,integral_mul_const]
  rw [show (∫ p, g (x,i,p)*W j p) = _ from h j]

theorem dot {W : Space → ℝ} (c : Continuous W)
    (h : ∀ j, Identical f g x i (fun p => W p * p j)) (b : Space) :
    Identical f g x i (fun p => W p * ⟪b,p⟫) := by
  have l := a.linear_combination x i (W:=fun j p => W p * p j)
    (fun j => by fun_prop) h b
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Finset.mul_sum,← mul_assoc]
  exact l

theorem total : (∫ p, g (x,i,p)) = ∫ p, f (x,i,p) := by
  simpa only [mul_one] using
    ((a x i).1 (fun _ => 1) continuous_const (fun _ _ _ => rfl)).1

theorem kinetic : Identical f g x i (shellK (masses i)) :=
  ((a x i).1 _ (shellK_smooth (masses_pos i)).continuous
    (fun p q h => by rw [shellK,shellK,h])).1

theorem momentum (X : Space) : Identical f g x i (fun p => ⟪X,p⟫) := by
  have d := (a x i).1 (fun _ => 1) continuous_const (fun _ _ _ => rfl)
  simpa only [one_mul] using a.dot x i (W:=fun _ => 1) continuous_const d.2.1 X

def invH (m : ℝ) (p : Space) := (m + shellK m p)⁻¹

omit a in
theorem invH_cont {m : ℝ} (p : 0 < m) : Continuous (invH m) :=
  (continuous_const.add (shellK_smooth p).continuous).inv₀
    (fun y => (add_pos_of_pos_of_nonneg p (shellK_nonneg m y)).ne')

omit a in
theorem invH_radial (m : ℝ) {p q : Space} (d : ‖p‖ = ‖q‖) : invH m p = invH m q := by
  rw [invH,invH,shellK,shellK,d]

theorem current (X : Space) :
    Identical f g x i (fun p => ⟪X,Bath.Burn.Rel.Profile.speedVector (masses i) p⟫) := by
  have c := invH_cont (masses_pos i)
  have d := (a x i).1 _ c (fun _ _ h => invH_radial _ h)
  simp only [Bath.Burn.Rel.Profile.speedVector,real_inner_smul_right]
  exact a.dot x i c d.2.1 X

theorem thermal : Identical f g x i
    (fun p => masses i * ‖Bath.Burn.Rel.Profile.speedVector (masses i) p‖^2 / 2) := by
  apply ((a x i).1 _ _ _).1
  · have c := Kernel.physical_speed_cont (masses_pos i)
    fun_prop
  intro p q h
  simp only [Bath.Burn.Rel.Profile.speedVector,norm_smul,shellK,h]

theorem stress (X Y : Space) :
    Identical f g x i (Kernel.stressTest (masses i) X Y) := by
  let s := invH (masses i)
  have c : Continuous s := invH_cont (masses_pos i)
  have d := (a x i).1 _ c (fun _ _ h => invH_radial _ h)
  have h (j : Fin 3) :
      Identical f g x i (fun p => s p * ⟪Y,p⟫ * p j) := by
    simp_rw [mul_right_comm (s _) ⟪Y,_⟫]
    exact a.dot x i (W:=fun p => s p * p j) (by fun_prop) (d.2.2 j) Y
  have k := a.dot x i (W:=fun p => s p * ⟪Y,p⟫) (by fun_prop) h X
  unfold Kernel.stressTest
  simp only [Bath.Burn.Rel.Profile.speedVector,real_inner_smul_right,
    mul_comm ⟪X,_⟫]
  exact k

end Moments

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
