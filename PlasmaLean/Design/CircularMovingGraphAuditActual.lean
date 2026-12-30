/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWeights
public import PlasmaLean.Design.CircularMovingGraphWallL2Piola

/-! # Square-integrable heights on the corrected physical sheets -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D K W : Set Space}
    {l μ p q : ℝ} {j : Jet K 0} {A B G F : VectorModes} {H : Space → Space}

/-- The magnetic part of twice the ideal energy in magnetic units.
The chart normals are inward. The squares of the two normal heights
make their sign convention immaterial. -/
def WallLowerL2 {A B G F : Map3} (v : TraceVacuum l j A B G F) (H : Space → Space)
    (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space) (C : ℝ) : Prop :=
  ∀ (f g : Label) (E : ℝ), WallL2.Square f → WallL2.Square g →
    WallTests (torusMap v.R v.z) (torusMap v.S v.w) v.F v.G (H+v.correction.Y)
      (core v.R v.z) (core v.S v.w) W f g E →
    E/2 + weightedRow i f f + weightedRow o g g ≤ E +
      Load.potential (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) f +
      Load.potential (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) g ∧
    i.loadHalf f + o.loadHalf g ≤ C*E ∧ WallL2.Half i f ∧ WallL2.Half o g

variable (v : TraceVacuum l j (evaluated A) (evaluated B) (evaluated G) (evaluated F))

private theorem small_four {δ : ℝ}
    (mi : movedPoint Ψ i = torusMap v.R v.z)
    (mo : movedPoint Ψ o = torusMap v.S v.w)
    {Ω : Set Space} (vac : VacuumField Ω H) (sub : K ⊆ Ω) (ej : j = jet K 0 H)
    (s : SmallPiola Ψ i l i.X A δ ∧ SmallPiola Ψ i l i.Y B δ ∧
      SmallPiola Ψ o l o.X G δ ∧ SmallPiola Ψ o l o.Y F δ) :
    SmallTraces i o l (piolaTrace Ψ i (v.F ∘ torusMap v.R v.z))
      (piolaTrace Ψ i (v.G ∘ torusMap v.R v.z)) (piolaTrace Ψ o (v.G ∘ torusMap v.S v.w))
      (piolaTrace Ψ o ((H+v.correction.Y) ∘ torusMap v.S v.w)) δ := by
  have a : v.F ∘ torusMap v.R v.z = l • evaluated A := funext v.trace₁
  have b : v.G ∘ torusMap v.R v.z = l • evaluated B := funext v.trace₂
  have c : v.G ∘ torusMap v.S v.w = l • evaluated G := funext v.trace₃
  have d : (H+v.correction.Y) ∘ torusMap v.S v.w = l • evaluated F := by
    have ev (p : ↥K) : jetValue j p = H p := by rw [ej,jetValue_vacuum vac sub]
    funext z
    have t := v.trace₄ z
    rw [ev] at t
    exact t
  rw [a,b,c,d]
  exact ⟨s.1 (by rw [mi]; exact v.tangent₁),
    s.2.1 (by rw [mi]; exact v.tangent₂),
    s.2.2.1 (by rw [mo]; exact v.tangent₃),
    s.2.2.2 (by rw [mo]; exact v.tangent₄)⟩

private theorem actual_frame {X Y : Space → Space} {L : Map3} {c : ℝ}
    (reg : RegularMove Ψ) (m : movedPoint Ψ i = L)
    (ea : X ∘ L = l • evaluated A) (eb : Y ∘ L = l • evaluated B)
    (ta : ∀ q, ∃ v, fderiv ℝ L q v = l • evaluated A q)
    (tb : ∀ q, ∃ v, fderiv ℝ L q v = l • evaluated B q)
    (pc : 0 < c) (gap : TraceGap (X ∘ L) (Y ∘ L) c) :
    WallL2.Frame i (piolaTrace Ψ i (X ∘ L)) (piolaTrace Ψ i (Y ∘ L)) := by
  subst L
  apply WallL2.frame i (reg.smooth.of_le (by decide)) reg.invert
  · rw [ea]
    exact (contDiff_const.smul (evaluated_two A)).of_le (by decide)
  · rw [eb]
    exact (contDiff_const.smul (evaluated_two B)).of_le (by decide)
  · intro q
    rw [show X (movedPoint Ψ i q) = l • evaluated A q from congrFun ea q]
    exact ta q
  · intro q
    rw [show Y (movedPoint Ψ i q) = l • evaluated B q from congrFun eb q]
    exact tb q
  intro q a eq
  by_contra nz
  have up := gap q a
  exact (mul_pos pc (norm_pos_iff.mpr nz)).not_ge
    (by simpa only [Function.comp_apply,eq,norm_zero] using up)

theorem StableLoads.lowerL2 {M : CurvedFace → ℝ → ℝ} {C δ : ℝ}
    (s : StableLoads M i o l W δ C) (r : ReferenceStack i o l μ p q U V D)
    (u : WallBuffer o K W) (reg : RegularMove Ψ)
    (dist : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ 2)
    (mi : movedPoint Ψ i = torusMap v.R v.z)
    (mo : movedPoint Ψ o = torusMap v.S v.w)
    (ei : Ψ '' core i.R i.z = core v.R v.z)
    (eo : Ψ '' core o.R o.z = core v.S v.w)
    (ew : Ψ '' W = W)
    {Ω : Set Space} (vac : VacuumField Ω H) (sub : K ⊆ Ω) (ej : j = jet K 0 H)
    (small : SmallPiola Ψ i l i.X A δ ∧ SmallPiola Ψ i l i.Y B δ ∧
      SmallPiola Ψ o l o.X G δ ∧ SmallPiola Ψ o l o.Y F δ)
    {T : SurfacePair →ₗ[ℝ] (Space → Space)} {z : SurfacePair}
    (mov : ∀ y, Ψ y = y + T z y)
    (bd : CurvatureBound i o l (M i l) (M o l) T (z,A,B,G,F)) :
    (∃ c, 0 < c ∧
      TraceGap (v.F ∘ torusMap v.R v.z) (v.G ∘ torusMap v.R v.z) c ∧
      TraceGap (v.G ∘ torusMap v.S v.w) ((H+v.correction.Y) ∘ torusMap v.S v.w) c) →
    WallLowerL2 v H i o Ψ W C := by
  rintro ⟨c,pc,g₁,g₂⟩
  have d : (H+v.correction.Y) ∘ torusMap v.S v.w = l • evaluated F := by
    have ev (p : ↥K) : jetValue j p = H p := by rw [ej,jetValue_vacuum vac sub]
    funext z
    have t := v.trace₄ z
    rw [ev] at t
    exact t
  have ai := actual_frame (A := A) (B := B) (l := l) reg mi (funext v.trace₁)
    (funext v.trace₂) v.tangent₁ v.tangent₂ pc g₁
  have ao := actual_frame (A := G) (B := F) (l := l) reg mo (funext v.trace₃)
    d v.tangent₃ v.tangent₄ pc g₂
  have tr := small_four v mi mo vac sub ej small
  obtain ⟨a,b⟩ := bd v vac sub ej reg mov (congrFun mi) (congrFun mo) ei eo
  obtain ⟨cj,cl⟩ := moved_jumps v reg (congrFun mi) (congrFun mo) vac sub
  intro f g E hf hg test
  exact WallL2.with_potentials r u ai ao (fun cf pf cg pg => s tr cf pf cg pg) cj cl a b hf hg
    (test.pull r u reg dist mi mo ei eo ew)


end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
