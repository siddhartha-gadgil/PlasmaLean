/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayLaunch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContinuation

/-! # A stress chosen before the kinetic parameters -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


/-- The same stress supplies both the input for the kinetic evolution
and the pointwise balance at launch. The smallness constant belongs
to the geometry and is chosen before the species and rate parameters. -/
structure Fitted (J : Gaps u) (W : Set Space) (M : ℝ) (S : ℝ → Ray.MatrixField) : Prop where
  positive : 0 < M
  ready : ∀ w : ℝ, 0 < w → ∀ᶠ Λ : ℝ in atTop, 0 < Λ ∧
    Correction J (w/Λ) M (S (w/Λ)) ∧
    ∀ {a : Preparation} {c N : ℝ} (z : Zone a c N) {e Rₘ C K D : ℝ}, 0 < D →
      LaunchResult J z e w Λ Rₘ C K D (S (w/Λ)) →
      LaunchStress.Initial v z W e w Λ Rₘ (C*K) D M (launch z e (J.state w Λ (S (w/Λ))))

theorem fitted (J : Gaps u) (o : IsOpen W) (i : faces v ⊆ W) :
    ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField, Fitted J W M S := by
  obtain ⟨P⟩ := Residual.profiles J
  obtain ⟨ε,M,p,m,t⟩ := Ray.solved P o i
  choose! S s using t
  obtain ⟨R,b⟩ := u.last.rolling
  obtain ⟨δ,f,h⟩ := (LaunchStress.faces_compact v).exists_cthickening_subset_open o i
  obtain ⟨η,g,j⟩ := LaunchStress.protection v
  refine ⟨M,S,m,?_⟩
  intro w pw
  filter_upwards [eventually_gt_atTop (0:ℝ),LaunchStress.shrink w p,LaunchStress.shrink w f,
    LaunchStress.shrink w g,LaunchStress.shrink w b.positive,
    LaunchStress.shrink w (div_pos (by norm_num : (0:ℝ) < 1/2) m)] with Λ l e f g n k
  have pwl := div_pos pw l
  obtain ⟨c,t',y,u⟩ := s _ ⟨pwl,e⟩
  have km : M * (w/Λ) ≤ 1/2 := by rw [mul_comm]; exact (le_div_iff₀ m).mp k
  refine ⟨l,c,?_⟩
  intro a c' N z e Rₘ C K D pd r
  exact LaunchStress.assemble r pw l m km pd c t' y u
    ((thickening_subset_cthickening _ _).trans ((cthickening_mono f _).trans h))
    b n (j _ ⟨pwl,g⟩)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
