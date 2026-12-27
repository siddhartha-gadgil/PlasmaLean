/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDAlembertMode

/-! # Exact local d’Alembert formula for observations of the three-dimensional Maxwell flow -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

private def E (i : Fin 3) : MaxwellGroup.Fiber →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp readE
private def B (i : Fin 3) : MaxwellGroup.Fiber →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp readB

private theorem Ee (i : Fin 3) (v : MaxwellGroup.Fiber) : E i v = readE v i := rfl
private theorem Be (i : Fin 3) (v : MaxwellGroup.Fiber) : B i v = readB v i := rfl

theorem dalembert (k : MaxwellGroup.Kernel) (U : MaxwellGroup.State)
    {g : ℝ → MaxwellGroup.State} (c : Continuous g)
    (W : ℝ → Space) (J : ℝ × ℝ → Space) (cj : Continuous J)
    {r T : ℝ}
    (h : ∀ s ∈ Icc 0 T, ∀ x ∈ closedBall (0 : Space) (r+T+1),
      k.observe (forced U g s) x = k.observe (forced U g s) (foot axis x))
    (e : ∀ x : ℝ, |x| ≤ r+T → readE (k.observe U (x • axis)) = 0)
    (b : ∀ x : ℝ, |x| ≤ r+T → readB (k.observe U (x • axis)) = W x)
    (n : ∀ x : ℝ, |x| ≤ r+T → W x 2 = 0)
    (d : ∀ s ∈ Icc 0 T, ∀ x : ℝ, |x| ≤ r+T →
      readE (k.observe (g s) (x • axis)) = -J (s,x))
    (z : ∀ s ∈ Icc 0 T, ∀ x : ℝ, |x| ≤ r+T →
      readB (k.observe (g s) (x • axis)) = 0)
    {y t : ℝ} (hy : |y| ≤ r) (ht : t ∈ Icc 0 T) :
    readE (k.observe (forced U g t) (y • axis)) = Planar.Line.electric W J (t,y) ∧
    readB (k.observe (forced U g t) (y • axis)) = Planar.Line.magnetic W J (t,y) := by
  have a := mode k U c h hy ht
  have m0 : (E 0 + B 1) (k.observe (forced U g t) (y • axis)) = Planar.Line.p₀ W J (t,y) := by
    apply a _ 1 (fun x => W x 1) (fun x => J x 0) (by norm_num) (by fun_prop)
    · intro v; simp [Ee,Be,readE,readB,axis,coord,block]
    · intro x hx; simp [Ee,Be,e x hx,b x hx]
    · intro s hs x hx; simp [Ee,Be,d s hs x hx,z s hs x hx]
  have m1 : (E 0 - B 1) (k.observe (forced U g t) (y • axis)) = Planar.Line.m₀ W J (t,y) := by
    apply a _ (-1) (fun x => -W x 1) (fun x => J x 0) (by norm_num) (by fun_prop)
    · intro v; simp [Ee,Be,readE,readB,axis,coord,block]; ring
    · intro x hx; simp [Ee,Be,e x hx,b x hx]
    · intro s hs x hx; simp [Ee,Be,d s hs x hx,z s hs x hx]
  have m2 : (E 1 - B 0) (k.observe (forced U g t) (y • axis)) = Planar.Line.p₁ W J (t,y) := by
    apply a _ 1 (fun x => -W x 0) (fun x => J x 1) (by norm_num) (by fun_prop)
    · intro v; simp [Ee,Be,readE,readB,axis,coord,block]
    · intro x hx; simp [Ee,Be,e x hx,b x hx]
    · intro s hs x hx; simp [Ee,Be,d s hs x hx,z s hs x hx]
  have m3 : (E 1 + B 0) (k.observe (forced U g t) (y • axis)) = Planar.Line.m₁ W J (t,y) := by
    apply a _ (-1) (fun x => W x 0) (fun x => J x 1) (by norm_num) (by fun_prop)
    · intro v; simp [Ee,Be,readE,readB,axis,coord,block]; ring
    · intro x hx; simp [Ee,Be,e x hx,b x hx]
    · intro s hs x hx; simp [Ee,Be,d s hs x hx,z s hs x hx]
  have m4 : E 2 (k.observe (forced U g t) (y • axis)) = Planar.Line.normal J (t,y) := by
    apply a _ 0 0 (fun x => J x 2) (by norm_num) (by fun_prop)
    · intro v; simp [Ee,readE,axis,coord,block]
    · intro x hx; simp [Ee,e x hx]
    · intro s hs x hx; simp [Ee,d s hs x hx]
  have m5 : B 2 (k.observe (forced U g t) (y • axis)) = Planar.Line.mode 0 0 0 (t,y) := by
    apply a _ 0 0 0 (by norm_num) continuous_zero
    · intro v; simp [Be,readB,axis,coord,block]
    · intro x hx; simp [Be,b x hx,n x hx]
    · intro s hs x hx; simp [Be,z s hs x hx]
  simp [Ee,Be] at m0 m1 m2 m3 m4 m5
  simp [Planar.Line.mode,Planar.Line.driven] at m5
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := Planar.Line.modes W J (t,y)
  constructor
  · ext i
    fin_cases i
    · linarith! only [m0,m1,w0,w1]
    · linarith! only [m2,m3,w2,w3]
    · exact m4.trans w4.symm
  · ext i
    fin_cases i
    · linarith! only [m2,m3,w2,w3]
    · linarith! only [m0,m1,w0,w1]
    · exact m5.trans w5.symm

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
