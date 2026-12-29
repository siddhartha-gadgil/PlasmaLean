/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSlopeFive

/-! # Classification of the first compatibility equation by the absolute normal strain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}


/-- The three normal derivative components consist of the prescribed
tangential part and one determined scalar normal component. -/
def fillNormal (Ψ : Space ≃ₜ Space) (o : CurvedFace)
    (f : Plane → ℝ) (T : Plane → Space) (z : Plane) :=
  T z + (f z - ⟪T z,movedNormal Ψ o z⟫) • movedNormal Ψ o z

structure TraceLaw (u : WallData v H μ p q b i o U J D W Ψ C)
    (γ : ℝ) (T : Plane → Space) (f : Plane → ℝ) : Prop where
  regular : FaceRegular o 5 f
  tests : ∀ Y : Space → Space, ContDiff ℝ 1 Y → Y ∘ movedPoint Ψ o = T →
    (Polarized u Y γ ↔ strain Ψ o Y = f)
  forced : ∀ m I ρ σ, Solution v H W μ p q ρ σ γ m I → IsPreconnected I → 0 ∈ I →
    I.Nontrivial → Material.velocity m.shell 0 ∘ movedPoint Ψ o = T →
    strain Ψ o (Material.velocity m.shell 0) = f
  realize : ∀ Ω, IsOpen Ω → frontier (core v.S v.w) ⊆ Ω →
    ∀ ρ σ : ℝ, 0 < ρ → 0 < σ → 1 < γ →
    ∀ B : Plane → Space, ContDiff ℝ 5 B → Single o B →
    ∃ X, ContDiff ℝ 5 X ∧ SameTrace v H Ω W μ p q ρ σ γ X X ∧
      X ∘ movedPoint Ψ o = T ∧ normalVector Ψ o X = fillNormal Ψ o f B ∧
      Polarized u X γ ∧ Balanced u X X γ

variable {f₀ : Plane → ℝ} {B : Plane → Space}

theorem fill_smooth (r : RegularMove Ψ) (h : FaceRegular o 5 f₀)
    (d : ContDiff ℝ 5 B) (s : Single o B) :
    ContDiff ℝ 5 (fillNormal Ψ o f₀ B) ∧ Single o (fillNormal Ψ o f₀ B) := by
  have t : ContDiff ℝ 5 (movedNormal Ψ o) := (r.normal_smooth o).of_le (by norm_num)
  refine ⟨d.add ((h.1.sub (d.inner ℝ t)).smul t),?_⟩
  intro y z e
  dsimp only [fillNormal]
  rw [s _ _ e,h.2 _ _ e,movedNormal_descends Ψ o _ _ e]

theorem strain_fill (r : RegularMove Ψ) (h : normalVector Ψ o X = fillNormal Ψ o f₀ B) :
    strain Ψ o X = f₀ := by
  funext z
  rw [strain,h,fillNormal,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,r.normal_unit,one_pow,mul_one,add_sub_cancel]

include u

theorem field_law (c : ContDiff ℝ 14 V)
    (k : ∀ z, 0 < ‖v.G (movedPoint Ψ o z)‖^2 + μ*q*γ) :
    ∃ f : Plane → ℝ, TraceLaw u γ (V ∘ movedPoint Ψ o) f := by
  obtain ⟨g,⟨d,m⟩,_⟩ := all_modes u c k le_rfl (stretch_five u c)
  let f := g + strain Ψ o V
  have j : FaceRegular o 5 f := by
    have i := strain_five u.reg o c
    refine ⟨d.1.add i.1,fun y z e => ?_⟩
    dsimp only [f]
    rw [Pi.add_apply,Pi.add_apply,d.2 _ _ e,i.2 _ _ e]
  have b : ContDiff ℝ 1 V := c.of_le (by norm_num)
  have t (Y : Space → Space) (y : ContDiff ℝ 1 Y) (w : Y ∘ movedPoint Ψ o = V ∘ movedPoint Ψ o) :
      Polarized u Y γ ↔ strain Ψ o Y = f := by
    have e := (trace_identity u (V:=V) rfl).mpr w
    have a := shift_continuous u.reg o y b
    have r : Represents u V γ (divergenceShift Ψ o Y V) ↔ divergenceShift Ψ o Y V = g :=
      ⟨fun q => Represents.unique u k a ⟨d.1.of_le (by simp),d.2⟩ q m,fun q => q.symm ▸ m⟩
    rw [polarized_shift u y b e a.1.continuous (fun _ => rfl),r,strain_shift u y b e,
      sub_eq_iff_eq_add]
  refine ⟨f,j,t,?_,?_⟩
  · intro m I ρ σ w hn z nt e
    have h := (trace_identity u (V:=V) rfl).mpr e
    exact (t _ (vel_reg w.motion.shell) e).mp
      (polarized_of_lift u w hn z nt (c.of_le (by norm_num)) (trace_agrees u h).symm)
  intro Ω a h ρ σ pr ps pg B r s
  obtain ⟨w,l⟩ := fill_smooth u.reg j r s
  obtain ⟨X,z,x,A,e,y⟩ := prescribe_derivative u c w l a h
  have u₀ : ContDiff ℝ 1 X := z.of_le (by norm_num)
  have u₁ : ContDiff ℝ 2 X := z.of_le (by norm_num)
  have g : tsupport X ⊆ W := fun _ hx => (A hx).1.2
  have i := (trace_identity u (V:=V) rfl).mp e
  have m := (t X u₀ i).mpr (strain_fill u.reg y)
  exact ⟨X,z,⟨u₁,x,A,fun _ _ => rfl,unrestricted u pr ps pg u₁ x g⟩,i,y,m,
    (polarized_iff u u₀ u₁ (wall_zero g) rfl).mp m⟩

/-- All smooth single-valued boundary velocities admit exactly one
compatible scalar normal strain. No normal velocity or preselected
finite tests are fixed in advance. -/
theorem universal_trace (c : ContDiff ℝ 14 B) (d : Single o B)
    (pg : 1 < γ) (k : ∀ z, 0 < ‖v.G (movedPoint Ψ o z)‖^2 + μ*q*γ) :
    ∃! f : Plane → ℝ, TraceLaw u γ B f := by
  obtain ⟨V,h,_,_,e⟩ := u.reg.trace o (n:=14) (by norm_num) c d isClosed_empty (empty_disjoint _)
  have v := field_law u h k
  rw [show V ∘ movedPoint Ψ o = B from funext e] at v
  obtain ⟨f,a⟩ := v
  refine ⟨f,a,fun g j => ?_⟩
  obtain ⟨X,x,_,i,_,m,_⟩ := a.realize univ isOpen_univ (subset_univ _) 1 1
    zero_lt_one zero_lt_one pg 0 contDiff_const (fun _ _ _ => rfl)
  exact ((j.tests X (x.of_le (by norm_num)) i).mp m).symm.trans
    ((a.tests X (x.of_le (by norm_num)) i).mp m)

theorem physical_trace (c : ContDiff ℝ 14 B) (d : Single o B)
    (pm : 0 < μ) (p₀ : 0 < q) (pg : 1 < γ) :
    ∃! f : Plane → ℝ, TraceLaw u γ B f := by
  have a := zero_lt_one.trans pg
  exact universal_trace u c d pg (fun _ => by positivity)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
