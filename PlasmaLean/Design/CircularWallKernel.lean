/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRotationMean
public import PlasmaLean.Design.CircularWallRotationUnique

/-! # Uniqueness for the pinned linear correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem Band.avg_scale {b A : ℝ} {f : ℂ → ℂ} (h : Band b A f) (p : 0 < b) (c : ℂ) :
    avg (fun z => c*f z) = c*avg f := by
  have z : avg (fun _ => 0) = 0 := by simp [avg_eq]
  simpa only [zero_add,z] using (Band.const b 0).avg_affine h p c

structure Based (b : ℝ) (f : ℂ → ℂ) : Prop where
  hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ f z
  per : ∀ z, f (z+2*π) = f z
  pin : f 0 = 0

theorem Based.sub {b : ℝ} {f g : ℂ → ℂ} (hf : Based b f) (hg : Based b g) :
    Based b (fun z => f z-g z) :=
  ⟨fun z hz => (hf.hol z hz).sub (hg.hol z hz),
    fun z => by rw [hf.per,hg.per],by simp [hf.pin,hg.pin]⟩

theorem translated_kernel {b Ω M ε W : ℝ} {X Y D T w η ξ : ℂ → ℂ} {c d : ℂ}
    (pb : 0 < b) (irr : Irrational (Ω/(2*π)))
    (hx : Band b M X) (hy : Band b ε Y) (hd : Band b M D) (ht : Band b M T)
    (ax : avg X = 1) (ay : avg Y = 0) (hw : Band b W w) (pin : w 0 = 0)
    (ew : ∀ z : ℂ, |z.im| < b → w (z+Ω)-w z = Y z)
    (nz : avg (fun z => D z+T z*w z) ≠ 0)
    (be : Based b η) (bx : Based b ξ)
    (ey : ∀ z : ℂ, |z.im| < b → η (z+Ω)-η z = d*X z+c*Y z)
    (ex : ∀ z : ℂ, |z.im| < b → ξ (z+Ω)-ξ z = T z*η z+c*D z) :
    c = 0 ∧ d = 0 ∧ ∀ z : ℂ, |z.im| < b → η z = 0 ∧ ξ z = 0 := by
  have eq := rotation_mean (f := fun z => d*X z+c*Y z) pb be.hol be.per ey
  rw [((Band.const _ d).mul hx).avg_affine hy pb,hx.avg_scale pb,ax,ay] at eq
  have dz : d = 0 := by simpa using eq
  have bw : Based b (fun z => c*w z) :=
    ⟨fun z hz => (hw.hol z hz).const_mul _,fun z => by rw [hw.per],by simp [pin]⟩
  have g := be.sub bw
  have ident (z : ℂ) (hz : |z.im| < b) : η z = c*w z := by
    apply sub_eq_zero.mp
    refine rotation_unique pb irr g.hol g.per g.pin ?_ z hz
    intro t ht'
    have j := ey t ht'
    rw [dz] at j
    linear_combination j - c*(ew t ht')
  have m := rotation_mean (f := fun z => c*(D z+T z*w z)) (Ω := Ω) pb bx.hol bx.per
    (fun z hz => by rw [ex z hz,ident z hz]; ring)
  rw [(hd.add (ht.mul hw)).avg_scale pb] at m
  have cz := (mul_eq_zero.mp m).resolve_right nz
  have et (z : ℂ) (hz : |z.im| < b) : η z = 0 := by rw [ident z hz,cz,zero_mul]
  refine ⟨cz,dz,fun z hz => ⟨et z hz,rotation_unique pb irr bx.hol bx.per bx.pin ?_ z hz⟩⟩
  intro t ht'
  apply sub_eq_zero.mp
  rw [ex t ht',et t ht',cz]
  ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
