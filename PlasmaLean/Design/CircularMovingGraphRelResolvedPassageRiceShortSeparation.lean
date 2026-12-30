/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortSlow

/-! # A compact separation of the incoming and outgoing momentum sets -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

variable {k : Preparation} {j : Chart A X} {ξ : Zone k c 1} {δ η : ℝ}

/-- A finite set of momentum indicators. Their support is bounded away
from zero, where the angular scattering coefficient can be singular. -/
structure Screen (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (δ : ℝ) where
  r : ℝ
  pos : 0 < r
  points : Finset Space
  safe : ∀ y ∈ points, 4*r ≤ ‖y‖
  detect : ∀ σ : ℝ, |σ| = 1 → ∀ s ∈ block ξ i ×ˢ angularCell,
    ∀ t ∈ block ξ i ×ˢ angularCell, δ < j.speed i σ s →
    j.speed i σ t ≤ 0 → dist (X s.2) (X t.2) ≤ r →
    ∃ y ∈ points, dist s.1.2 y < r ∧ 2*r < dist t.1.2 y

private theorem separation (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (e : 0 < δ) :
    ∃ r > (0:ℝ), ∀ σ : ℝ, |σ| = 1 → ∀ s ∈ block ξ i ×ˢ angularCell,
      ∀ t ∈ block ξ i ×ˢ angularCell, δ < j.speed i σ s →
      j.speed i σ t ≤ 0 → 4*r ≤ ‖s.1.2‖ ∧
      4*r ≤ dist s.1.2 t.1.2 + dist (X s.2) (X t.2) := by
  let K := block ξ i ×ˢ angularCell
  let E := ℝ × Incident × Incident
  let T : Set E := (Icc (-1) 1 ×ˢ K ×ˢ K) ∩
    ({z | δ ≤ j.speed i z.1 z.2.1} ∩ {z | j.speed i z.1 z.2.2 ≤ 0})
  let F (z : E) := min ‖z.2.1.1.2‖
    (dist z.2.1.1.2 z.2.2.1.2 + dist (X z.2.1.2) (X z.2.2.2))
  have a : IsCompact K := (block_compact ξ i).prod (isCompact_Icc.prod isCompact_Icc)
  have b : IsCompact T := by
    have u := j.cn
    have v := (SI.speed_smooth i).continuous
    apply (isCompact_Icc.prod (a.prod a)).inter_right
    apply IsClosed.inter
    · exact isClosed_le continuous_const (by unfold Chart.speed; fun_prop)
    exact isClosed_le (by unfold Chart.speed; fun_prop) continuous_const
  have f : Continuous F := by
    have k := j.smooth.continuous
    unfold F
    fun_prop
  have p : ∀ z ∈ T, 0 < F z := by
    rintro ⟨σ,s,t⟩ ⟨_,u,v⟩
    have g : 0 < j.speed i σ s := e.trans_le u
    refine lt_min (norm_pos_iff.mpr ?_) ?_
    · intro y
      change s.1.2 = 0 at y
      simp [Chart.speed,SI.speed,Capped.speedField,y] at g
    by_cases a : s.1.2 = t.1.2
    · have m : X s.2 ≠ X t.2 := by
        intro w
        rw [Chart.speed,a,j.fibre _ _ w] at g
        exact g.not_ge v
      exact add_pos_of_nonneg_of_pos dist_nonneg (dist_pos.mpr m)
    exact add_pos_of_pos_of_nonneg (dist_pos.mpr a) dist_nonneg
  have l : ∃ r > (0:ℝ), ∀ z ∈ T, 4*r ≤ F z := by
    rcases T.eq_empty_or_nonempty with m|m
    · exact ⟨1,one_pos,by simp [m]⟩
    obtain ⟨y,k,c⟩ := b.exists_isMinOn m f.continuousOn
    exact ⟨F y/4,div_pos (p y k) (by norm_num),fun z q => by
      rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      exact c q⟩
  obtain ⟨r,k,l⟩ := l
  exact ⟨r,k,fun σ h s m t n g v => le_min_iff.mp
    (l (σ,s,t) ⟨⟨abs_le.mp h.le,m,n⟩,g.le,v⟩)⟩


theorem screen (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (e : 0 < δ) :
    Nonempty (Screen j ξ i δ) := by
  obtain ⟨r,p,g⟩ := separation j ξ i e
  let H := (Prod.snd '' block ξ i) ∩ {y | 4*r ≤ ‖y‖}
  have a : IsCompact H := ((block_compact ξ i).image continuous_snd).inter_right
    (isClosed_le continuous_const continuous_norm)
  obtain ⟨E,h,f,q⟩ := a.finite_cover_balls p
  refine ⟨⟨r,p,f.toFinset,fun y m => (h (f.mem_toFinset.mp m)).2,?_⟩⟩
  intro σ b s c t d u v w
  obtain ⟨l,i⟩ := g σ b s c t d u v
  obtain ⟨y,k⟩ := mem_iUnion.mp (q (show s.1.2 ∈ H from ⟨⟨s.1,c.1,rfl⟩,l⟩))
  obtain ⟨o,t₀⟩ := mem_iUnion.mp k
  have m := mem_ball.mp t₀
  refine ⟨y,f.mem_toFinset.mpr o,m,?_⟩
  have z := dist_triangle s.1.2 y t.1.2
  rw [dist_comm y] at z
  linarith

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
