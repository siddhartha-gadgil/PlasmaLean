/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditPair

/-! # Closed normal collars and unrestricted smooth scalar windows -/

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

namespace Audit
open FiniteLift WallVacuum

namespace Custom

variable {Ψ : Space ≃ₜ Space} {i o : CurvedFace} {W : Set Space}

/-- Injectivity on the closed band and local inverse charts on its open part.
We impose no regularity of the inverse at either rim. -/
structure Normal (Ψ : Space ≃ₜ Space) (i : CurvedFace) where
  width : ℝ
  pos : 0 < width
  unique : ∀ r s : ℝ, |r| ≤ width → |s| ≤ width → ∀ q p : Plane,
    tube Ψ i (r,q) = tube Ψ i (s,p) → r = s ∧ i.toTestFace.map q = i.toTestFace.map p
  localInverse : ∀ r : ℝ, |r| < width → ∀ p : Plane, tube Ψ i (r,p) ∈ patches Ψ i width

/-- The prescribed cutoff can change sign and need not be radial or monotone. -/
structure Window (d : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  supp : tsupport χ ⊆ Ioo (-d) d
  near : χ =ᶠ[𝓝 0] fun _ => 1

def Normal.band (b : Normal Ψ i) : Set Space := tube Ψ i '' cellBand b.width

/-- The bands are fixed independently of the cutoffs. -/
structure Bands (Ψ : Space ≃ₜ Space) (i o : CurvedFace) (W : Set Space) where
  first : Normal Ψ i
  second : Normal Ψ o
  disjoint : Disjoint first.band second.band
  inside : first.band ∪ second.band ⊆ W

/-- The previously constructed normal coordinates give examples of these
bands. Their original choice of cutoff plays no role. -/
def normal (a : Audit.Collar Ψ i) : Normal Ψ i where
  width := a.window.rOut
  pos := a.window.rOut_pos
  unique r s h k := a.sep r s (h.trans_lt a.small) (k.trans_lt a.small)
  localInverse r h p := by
    obtain ⟨T,c,e⟩ := a.charts (a.ray_mem h.le p)
    obtain ⟨t,u⟩ := e.self_of_nhds
    have f := (a.sep _ _ t (h.trans a.small) _ p u).1
    refine ⟨T,c,?_⟩
    have j := c.continuousAt.fst.abs.eventually (gt_mem_nhds (f.symm ▸ h :
      |(T (tube Ψ i (r,p))).1| < a.window.rOut))
    exact j.and (e.mono fun _ hx => hx.2)

def bands (a : Audit.Collars Ψ i o W) : Bands Ψ i o W :=
  ⟨normal a.first,normal a.second,a.disjoint,a.inside⟩

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

theorem available (u : WallData v H μ p q b i o U J D W Ψ C) :
    Nonempty (Bands Ψ i o W) := (Audit.collars u).map bands

end Custom
end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
