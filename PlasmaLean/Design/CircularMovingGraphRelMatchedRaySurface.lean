/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayCollect

/-! # Relative symmetric stress on a complete surface layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank

open PhaseData Dilute.FirstFlux Forms CoilControl CoilControl.SmoothBoundary CurvedFace Mollifier Mollifier.Residual

variable {O K W U V : Set Space} {b : Surface O} {r M : ℝ}
  {f : Space → Space} {ψ φ χ : Space → ℝ}


theorem Collar.solve (g : Collar b W U) (m : 0 < M) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ r ∈ Ioc (0:ℝ) ε,
      ∀ f : Space → Space, Estimates b r M f → Balanced f →
        Relative W (fraction r O) r B f := by
  obtain ⟨x,hx⟩ := g.connected.nonempty
  obtain ⟨φ,a,s⟩ := anchor_in g.op hx
  obtain ⟨δ,n,q⟩ := g.full
  obtain ⟨η,A,i,p,y⟩ := g.collect a s m
  obtain ⟨ε,N,k,h,e⟩ := layer_integral b m
  obtain ⟨B,j,w⟩ := root_relative g.inside a s (closed_layer b 1) h.le
  refine ⟨min (min 1 δ) (min η ε),A+B+1,by positivity,by positivity,?_⟩
  intro r hr f d t
  obtain ⟨hd,he⟩ := le_min_iff.mp hr.2
  obtain ⟨r₁,rδ⟩ := le_min_iff.mp hd
  obtain ⟨rη,rε⟩ := le_min_iff.mp he
  have l := (Inward.supported d).trans (cthickening_mono r₁ _)
  have u := e r ⟨hr.1,rε⟩ f d _ l
  have v := y r ⟨hr.1,rη⟩ f d
  have z := w (fraction r O) (fun x => (Mollifier.range hr.1 O x).1)
    (q r ⟨hr.1,rδ⟩) r ⟨hr.1.le,r₁⟩ f t l u
  have tot : Relative W (fraction r O) r (A+B) f := by
    simpa only [sub_add_cancel] using v.add z
  exact tot.mono (fun x => (Mollifier.range hr.1 O x).1) hr.1.le
    (le_add_of_nonneg_right zero_le_one)

/-- Uniform stress estimate on a complete regular face. The open
neighbourhood is fixed before taking the transition width to zero. -/
theorem surface {d : Space → ℝ} (l : Level b d) (o : IsOpen W) (s : frontier O ⊆ W)
    (m : 0 < M) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ r ∈ Ioc (0:ℝ) ε,
      ∀ f : Space → Space, Estimates b r M f → Balanced f →
        Relative W (fraction r O) r B f := by
  obtain ⟨_,g⟩ := Inward.collar l o s
  exact g.solve m

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
