/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallConstant
public import PlasmaLean.Design.CircularWallThickness

/-! # Constant extensions discharge the finite directional tests -/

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

def ClockFace.Thin (f : ClockFace) (T : FaceTest) (C E D F r : ℝ) :=
  f.Tests T C E D F r ∧ ‖T (fun q => (f.speed q : ℂ))‖^2 ≤ C*(r*E+F)

theorem ClockFace.small_modes (f : ClockFace) {C η : ℝ}
    (pc : 0 < C) (pe : 0 < η) (S : Finset FaceMode) :
    ∃ d : ℝ, 0 < d ∧ ∀ (T : FaceTest) (E D F h : ℝ), 0 < h → h < d → 0 ≤ E → 0 ≤ F →
    f.Thin T C E D F h → f.Low T (η*(E+F/h)) S := by
  obtain ⟨d,pd,go⟩ := thickness pc pe S
  refine ⟨d,pd,?_⟩
  rintro T E D F h ph hd pE pF ⟨⟨_,_,_,test⟩,mean⟩
  obtain ⟨m,b⟩ := go h E F ph hd pE pF
  refine ⟨mean.trans m,?_⟩
  intro k hk
  obtain ⟨an,per,cost,bulk⟩ := constant_wave k
  have le := test (fun q => f.speed q • (f.ω,1)) f.vel (fun _ => faceWave k) an
    (fun _ => per)
  rw [bulk,cost] at le
  exact le.trans (b k hk)

theorem thin_energy (i : ClockFace) {C J : ℝ} (pc : 0 < C) (pj : 0 < J) :
    ∃ d : ℝ, 0 < d ∧
    ∀ (o : ClockFace) (L h : ℝ), 0 < L → 0 < h → h < d →
    ∃ e K : ℝ, 0 < e ∧ 0 < K ∧
    ∀ (f g : FaceTest) (r E D F W P : ℝ), 0 < r → r < e →
    0 ≤ E → 0 ≤ D → 0 ≤ F → 0 ≤ P →
    o.Thin g L E F 0 r → i.Thin f C E D F h →
    E + P - J*(D+F) ≤ W →
    E/2 + P ≤ W ∧
      halfCost (i.modes f) + halfCost (o.modes g) ≤ K*W := by
  obtain ⟨S,η,pη,go⟩ := clock_energy i pc pj
  obtain ⟨d,pd,inner⟩ := i.small_modes pc pη S
  refine ⟨d,pd,?_⟩
  intro o L h pl ph hd
  obtain ⟨T,δ,K,pδ,pk,get⟩ := go o L h pl ph
  obtain ⟨e,pe,outer⟩ := o.small_modes pl pδ T
  refine ⟨e,K,pe,pk,?_⟩
  intro f g r E D F W P pr re hE hD hF hP og fi lower
  refine get f g r E D F W P pr hE hD hF hP og.1 ?_ fi.1
    (inner f E D F h ph hd hE hF fi) lower
  simpa using outer g E F 0 r pr re hE le_rfl og

end Persist

end PlasmaLean.Circular.Construction.Flow
