/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSpectral

/-! # A two-face energy criterion stated in terms of collar tests -/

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

structure TestFace where
  R : ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  X : Space → Space
  Y : Space → Space
  ω : ℝ
  irr : Irrational ω
  emb : EmbeddedTorus R z
  ak : AnalyticOnNhd ℝ (torusMap R z) univ
  ax : AnalyticOnNhd ℝ (X ∘ torusMap R z) univ
  ay : AnalyticOnNhd ℝ (Y ∘ torusMap R z) univ
  frame : WallFrame (torusMap R z) (X ∘ torusMap R z) (Y ∘ torusMap R z)

def TestFace.Tests (f : TestFace) (T : FaceTest) (C E D F r : ℝ) :=
  let K := torusMap f.R f.z
  SurfaceTests T K (f.X ∘ K) (f.Y ∘ K) C E D F r

theorem collar_energy (i : TestFace) {C J : ℝ} (pc : 0 < C) (pj : 0 < J) :
    ∃ (S : Finset FaceMode) (η : ℝ), 0 < η ∧
    ∀ (o : TestFace) (L h : ℝ), 0 < L → 0 < h →
    ∃ (T : Finset FaceMode) (δ K : ℝ), 0 < δ ∧ 0 < K ∧
    ∀ (f g : FaceTest) (r E D F W P : ℝ), 0 < r → 0 ≤ E → 0 ≤ D → 0 ≤ F → 0 ≤ P →
    o.Tests g L E F 0 r → LowTests g o.ω (δ*E) T →
    i.Tests f C E D F h → LowTests f i.ω (η*(E+F/h)) S →
    E + P - J*(D+F) ≤ W →
    E/2 + P ≤ W ∧
      halfCost (fun k => f (faceWave k)) + halfCost (fun k => g (faceWave k)) ≤ K*W := by
  obtain ⟨A,pa,a⟩ := i.frame.spectral i.emb i.ak i.ax i.ay pc
  obtain ⟨S,η,pη,go⟩ := paired_energy i.irr pa pj
  refine ⟨S,η,pη,?_⟩
  intro o L h pl ph
  obtain ⟨B,pb,b⟩ := o.frame.spectral o.emb o.ak o.ax o.ay pl
  obtain ⟨T,δ,K,pd,pk,get⟩ := go o.ω B (1/h) o.irr pb (by positivity)
  refine ⟨T,δ,K,pd,pk,?_⟩
  intro f g r E D F W P pr pe pD pF pp og lg fi li lower
  refine get (fun k => f (faceWave k)) (fun k => g (faceWave k)) E D F W P pe pp ?_ ?_ lower
  · simpa using b g E F 0 r o.ω (δ*E) T pe pF le_rfl pr og lg
  · simpa only [one_div,inv_mul_eq_div] using
      a f E D F h i.ω (η*(E+F/h)) S pe pD pF ph fi li

end Persist

end PlasmaLean.Circular.Construction.Flow
