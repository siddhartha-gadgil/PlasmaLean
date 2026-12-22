/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockSpectral

/-! # A clock-weighted energy criterion in the exterior field directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem TestFace.Realizes.clock {f : TestFace} {K : Map3} {X Y : Space → Space} {x r : ℝ}
    (h : f.Realizes K X Y x r) (pr : 0 < r) :
    ∃ i : ClockFace, i.toTestFace = f ∧ i.X = X ∧ i.Y = Y ∧ i.ω = x ∧ i.lower = r ∧
      range i.toTestFace.map = range K := by
  obtain ⟨hx,hy,hω,e,w,aw,vel⟩ := h
  subst x X Y
  exact ⟨⟨f,w,aw,r,pr,fun q => (vel q).1,fun q => (vel q).2.2⟩,
    rfl,rfl,rfl,rfl,rfl,e⟩

theorem clock_energy (i : ClockFace) {C J : ℝ} (pc : 0 < C) (pj : 0 < J) :
    ∃ (S : Finset FaceMode) (η : ℝ), 0 < η ∧
    ∀ (o : ClockFace) (L h : ℝ), 0 < L → 0 < h →
    ∃ (T : Finset FaceMode) (δ K : ℝ), 0 < δ ∧ 0 < K ∧
    ∀ (f g : FaceTest) (r E D F W P : ℝ), 0 < r → 0 ≤ E → 0 ≤ D → 0 ≤ F → 0 ≤ P →
    o.Tests g L E F 0 r → o.Low g (δ*E) T →
    i.Tests f C E D F h → i.Low f (η*(E+F/h)) S →
    E + P - J*(D+F) ≤ W →
    E/2 + P ≤ W ∧
      halfCost (i.modes f) + halfCost (o.modes g) ≤ K*W := by
  obtain ⟨A,pa,a⟩ := i.spectral pc
  obtain ⟨S,η,pη,go⟩ := paired_energy i.irr pa pj
  refine ⟨S,η,pη,?_⟩
  intro o L h pl ph
  obtain ⟨B,pb,b⟩ := o.spectral pl
  obtain ⟨T,δ,K,pd,pk,get⟩ := go o.ω B (1/h) o.irr pb (by positivity)
  refine ⟨T,δ,K,pd,pk,?_⟩
  intro f g r E D F W P pr pe pD pF pp og lg fi li lower
  refine get (i.modes f) (o.modes g) E D F W P pe pp ?_ ?_ lower
  · simpa using b g E F 0 r (δ*E) T pe pF le_rfl pr og lg
  · simpa only [one_div,inv_mul_eq_div] using
      a f E D F h (η*(E+F/h)) S pe pD pF ph fi li

end Persist

end PlasmaLean.Circular.Construction.Flow
