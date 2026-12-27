/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallParam

/-! # Small Piola errors along moving interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

/-- One open trace condition for all four transported surface densities. -/
theorem wall_small (i o : CurvedFace) (l : ℝ) (F : SurfacePair →ₗ[ℝ] (Space → Space))
    (sm : ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2))
    {M : ℝ} (pm : 0 < M) :
    NearTraces i o {z | ∀ Ψ : Space ≃ₜ Space, RegularMove Ψ →
      (∀ y, Ψ y = y + F z.1 y) →
      SmallPiola Ψ i l i.X z.2.1 M ∧ SmallPiola Ψ i l i.Y z.2.2.1 M ∧
      SmallPiola Ψ o l o.X z.2.2.2.1 M ∧ SmallPiola Ψ o l o.Y z.2.2.2.2 M} := by
  intro A B C D a b c d
  have f := small_piola i l F sm pm A a (fun q => ⟨_,i.components.1 q⟩)
  have g := small_piola i l F sm pm B b (fun q => ⟨_,i.components.2 q⟩)
  have h := small_piola o l F sm pm C c (fun q => ⟨_,o.components.1 q⟩)
  have k := small_piola o l F sm pm D d (fun q => ⟨_,o.components.2 q⟩)
  let p : TraceTuple := (0,A,B,C,D)
  have af : Tendsto (fun z : TraceTuple => (z.1,z.2.1)) (𝓝 p) (𝓝 (0,A)) :=
    (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have ag : Tendsto (fun z : TraceTuple => (z.1,z.2.2.1)) (𝓝 p) (𝓝 (0,B)) :=
    (continuous_fst.prodMk continuous_snd.snd.fst).continuousAt
  have ah : Tendsto (fun z : TraceTuple => (z.1,z.2.2.2.1)) (𝓝 p) (𝓝 (0,C)) :=
    (continuous_fst.prodMk continuous_snd.snd.snd.fst).continuousAt
  have ak : Tendsto (fun z : TraceTuple => (z.1,z.2.2.2.2)) (𝓝 p) (𝓝 (0,D)) :=
    (continuous_fst.prodMk continuous_snd.snd.snd.snd).continuousAt
  filter_upwards [af.eventually f, ag.eventually g, ah.eventually h, ak.eventually k]
    with z hf hg hh hk
  intro Ψ reg mov
  exact ⟨hf Ψ reg mov,hg Ψ reg mov,hh Ψ reg mov,hk Ψ reg mov⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
