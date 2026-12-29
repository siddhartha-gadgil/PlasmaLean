/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressAssemble

/-! # A single family of stress corrections for every six-species packet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel Average InnerProductSpace
open Fields.QSRank Vacuum RelBackground
open Mild.Pulse.Spatial
open PhaseData Forms Contract PolynomialField Design.RationalStellarator
namespace LaunchStress
open Mollifier Mollifier.Residual
variable {τ β : ℝ} {v : Device τ β} {r w L M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
variable {P : Profiles J} {x : Space}
variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

/-- One-dimensional small parameter at reference scale. No moment or
regularity condition on a particle distribution is part of this input. -/
def Solved (P : Profiles J) (W : Set Space) : Prop :=
  ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ r ∈ Ioc (0:ℝ) ε, ∃ S : Ray.MatrixField,
    Correction J r M S ∧ Tubes P r ∧ (∀ x ∉ W, S x = 0) ∧
    ∀ x ∈ closure v.W, ∀ e, fieldDiv (fun y => S y e) x = -⟪P.total r x,e⟫

/-- The device, winding, two embedded magnetic tori and reference collars
are chosen before the smoothing width. All phase-space constants are
independent of the device size and uniform over the allowed widths. -/
def Realized (v : Device τ β) (z : Zone a c N) (W : Set Space) (q : ℝ) : Prop :=
  ∃ w₀ Rₘ C D M : ℝ, 0 < w₀ ∧ 0 < Rₘ ∧ 0 < C ∧ 0 < D ∧ 0 < M ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ᶠ L : ℝ in atTop, ∃ F, Initial v z W q w L Rₘ C D M F

variable {W : Set Space}

theorem shrink (w : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ L : ℝ in atTop, w/L ≤ ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (w/ε)] with L l k
  exact (div_le_iff₀ l).mpr (by rw [mul_comm]; exact (div_le_iff₀ p).mp k)

/-- Neither the corrections nor the field depend on the choice of
spectrum or charge scale. Their pointwise kinetic realization does. -/
theorem family (o : IsOpen W) (i : faces v ⊆ W) (a : Solved P W) :
    ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField, 0 < M ∧
      ∀ {a : Preparation} {c N : ℝ} (z : Zone a c N) {q : ℝ}, 0 < q →
      ∃ w₀ Rₘ C D : ℝ, 0 < w₀ ∧ 0 < Rₘ ∧ 0 < C ∧ 0 < D ∧
        ∀ w : ℝ, w₀ ≤ w → ∀ᶠ L : ℝ in atTop,
          Initial v z W q w L Rₘ C D M (launch z q (J.state w L (S (w/L)))) := by
  obtain ⟨ε,M,p,m,e⟩ := a
  choose! S s using e
  obtain ⟨R,b⟩ := u.last.rolling
  obtain ⟨δ,f,h⟩ := (faces_compact v).exists_cthickening_subset_open o i
  obtain ⟨η,g,t⟩ := protection v
  refine ⟨M,S,m,?_⟩
  intro a c N z q pq
  obtain ⟨w₀,Rₘ,C,K,D,h₀,p₀,c₀,k₀,d₀,j⟩ := J.realize_device z pq M
  refine ⟨w₀,Rₘ,C*K,D,h₀,p₀,mul_pos c₀ k₀,d₀,?_⟩
  intro w hw
  have pw := h₀.trans_le hw
  filter_upwards [eventually_gt_atTop (0:ℝ),j w hw,shrink w p,shrink w f,shrink w g,
    shrink w b.positive,shrink w (div_pos (by norm_num : (0:ℝ) < 1/2) m)]
    with L l d e f g n k
  have pwl := div_pos pw l
  obtain ⟨c,t',y,u⟩ := s _ ⟨pwl,e⟩
  have km : M * (w/L) ≤ 1/2 := by rw [mul_comm]; exact (le_div_iff₀ m).mp k
  exact assemble (d _ c) pw l m km d₀ c t' y u
    ((thickening_subset_cthickening _ _).trans ((cthickening_mono f _).trans h))
    b n (t _ ⟨pwl,g⟩)

theorem realize (z : Zone a c N) (pq : 0 < q) (o : IsOpen W) (i : faces v ⊆ W)
    (h : Solved P W) : Realized v z W q := by
  obtain ⟨M,S,m,e⟩ := family o i h
  obtain ⟨w₀,Rₘ,C,D,d,p,c,b,f⟩ := e z pq
  exact ⟨w₀,Rₘ,C,D,M,d,p,c,b,m,fun w hw => (f w hw).mono fun _ t => ⟨_,t⟩⟩

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
