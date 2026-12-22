/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallWeighted

/-! # The inverse frame coefficients admit weighted collar tests -/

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

def ExtensionBound (a : Label) :=
  ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset FaceMode) (b : FaceMode → ℂ),
    ∃ F : ℝ → Plane → ℂ, F 0 = (fun z => (a z : ℂ)) * facePoly S b ∧
      AnalyticOnNhd ℝ (Function.uncurry F) univ ∧ (∀ r, FacePeriodic (F r)) ∧
      ∀ h : ℝ, 0 < h →
      (∫ r in (0:ℝ)..h, cylinderFirst F r) ≤ C * faceBudget S b ∧
      faceFirst (F h) ≤ C*((1/h)*faceBudget S b)

theorem WallFrame.extensions {R z : ℝ → ℝ → ℝ} {X Y : Space → Space}
    (emb : EmbeddedTorus R z)
    (h : WallFrame (torusMap R z) (X ∘ torusMap R z) (Y ∘ torusMap R z)) (w : Plane) :
    ∃ (U V : Plane → Plane) (a b : Label),
      (∀ q, fderiv ℝ (torusMap R z) q (U q) = X (torusMap R z q)) ∧
      (∀ q, fderiv ℝ (torusMap R z) q (V q) = Y (torusMap R z q)) ∧
      AnalyticOnNhd ℝ a univ ∧ AnalyticOnNhd ℝ b univ ∧
      (∀ q, a q • U q + b q • V q = w) ∧
      (∀ d, (∀ q, torusMap R z (q+d) = torusMap R z q) →
        ∀ q, a (q+d) = a q ∧ b (q+d) = b q) ∧
      ExtensionBound a ∧ ExtensionBound b := by
  obtain ⟨U,V,au,av,du,dv,det,per,_⟩ := h
  obtain ⟨a,b,aa,ab,rep,eq⟩ := frame_inverse au av det w
  have period (d : Plane) (e : ∀ q, torusMap R z (q+d) = torusMap R z q) (q : Plane) :
      a (q+d) = a q ∧ b (q+d) = b q := by
    obtain ⟨l,r⟩ := per d e (fun t => congrArg X (e t)) (fun t => congrArg Y (e t)) q
    exact eq _ _ l r
  have px (s t) : a (s+2*π,t) = a (s,t) ∧ b (s+2*π,t) = b (s,t) := by
    simpa using period (2*π,0) emb.periodicTorus.torusMap_add_θ (s,t)
  have pu (s t) : a (s,t+2*π) = a (s,t) ∧ b (s,t+2*π) = b (s,t) := by
    simpa using period (0,2*π) emb.periodicTorus.torusMap_add_φ (s,t)
  refine ⟨U,V,a,b,du,dv,aa,ab,rep,period,?_,?_⟩
  · exact weighted_extension (a := fun q => (a q : ℂ))
      (fun q v => (Complex.ofRealCLM.analyticAt _).comp (aa q v))
      ⟨fun s t => by simp [(px s t).1],fun s t => by simp [(pu s t).1]⟩
  · exact weighted_extension (a := fun q => (b q : ℂ))
      (fun q v => (Complex.ofRealCLM.analyticAt _).comp (ab q v))
      ⟨fun s t => by simp [(px s t).2],fun s t => by simp [(pu s t).2]⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
