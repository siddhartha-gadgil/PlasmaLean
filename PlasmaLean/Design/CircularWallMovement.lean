/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLayerBound
public import PlasmaLean.Design.CircularWallRegionIntegral

/-! # Uniform thresholds for a moving interface and both pressure extensions -/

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

open PhaseData
namespace CurvedFace

structure Motion.Moved {i : CurvedFace} (m : i.Motion) (s : ℝ) (D E Ω : Set Space) : Prop where
  change : i.Changes (fun q => m.h q s) D E
  sweep : ∀ P : Space → ℝ, ContinuousOn P Ω → m.SweepIntegrable P s ∧
    m.swept P s = i.change (fun q => m.h q s) P
  plus : ∀ P : Space → ℝ, ContinuousOn P Ω →
    IntegrableOn P (i.tube '' layer (fun _ => 0) (fun q => m.h q s))
  minus : ∀ P : Space → ℝ, ContinuousOn P Ω →
    IntegrableOn P (i.tube '' layer (fun q => m.h q s) (fun _ => 0))

theorem movement {i : CurvedFace} {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (ran : range i.toTestFace.map = range (torusMap R z))
    (out : i.Outward (core R z)) {Ω : Set Space} (op : IsOpen Ω)
    (sub : range i.toTestFace.map ⊆ Ω) :
    ∃ d ε : ℝ, 0 < d ∧ 0 < ε ∧ ∀ (Φ : Space ≃ₜ Space) (m : i.Motion) (s : ℝ),
      (∀ x, dist (Φ x) x < ε) → ContDiff ℝ 1 (fun q => m.h q s) →
      i.Descends (fun q => m.h q s) → (∀ q, |m.h q s| < d) →
      (∀ q r, m.a q r = i.factorAt (r,q)) →
      Φ '' range (torusMap R z) = range (fun q => i.tube (m.h q s,q)) →
      m.Moved s (core R z) (Φ '' core R z) Ω := by
  obtain ⟨a,ε,pa,pe,go⟩ := changed emb ran out
  obtain ⟨b,pb,sweep⟩ := i.sweep_radius op sub
  obtain ⟨c,pc,layerBound⟩ := i.layer_bound op sub
  refine ⟨min a (min b c),ε,lt_min pa (lt_min pb pc),pe,?_⟩
  intro Φ m s close ch des small jac bd
  have sc (q) := (lt_min_iff.mp (lt_min_iff.mp (small q)).2).2
  have zc : ∀ _ : Plane, |(0:ℝ)| < c := fun _ => by simpa using pc
  exact ⟨go Φ _ close ch des (fun q => (lt_min_iff.mp (small q)).1) bd,
    sweep m s ch.continuous (fun q => (lt_min_iff.mp (lt_min_iff.mp (small q)).2).1) jac,
    layerBound _ _ zc sc,layerBound _ _ sc zc⟩

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
