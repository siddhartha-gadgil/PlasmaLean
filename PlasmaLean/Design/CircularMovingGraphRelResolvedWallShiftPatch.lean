/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftCell

/-! # Adding conditional bounds without paying for the size of the cover -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

variable {X : Set Book} {C : ℝ}

theorem mass_split [IsFiniteMeasure Q] (G T X : Set Book)
    (m : MeasurableSet G) (s : MeasurableSet T) :
    (Q.restrict (G ∩ T)).real X + (Q.restrict (G \ T)).real X = (Q.restrict G).real X := by
  have u (R : Set Book) (h : MeasurableSet R) :
      (Q.restrict R).real X = Q.real (X ∩ R) := by
    rw [measureReal_def,measureReal_def,Measure.restrict_apply' h]
  rw [u _ (m.inter s),u _ (m.diff s),u _ m,← inter_assoc,
    show X ∩ (G \ T) = (X ∩ G) \ T from by ext; simp [and_assoc] ]
  exact measureReal_inter_add_sdiff s

/-- Remove one ball at a time, charging the start of a path only once. -/
theorem patch [IsFiniteMeasure Q] (s : Finset Space)
    (u : ∀ H : Set Book, (∀ t : I, MeasurableSet[available t] H) → ∀ c : Space,
      (∀ᵐ z ∂Q.restrict H, origin z ∈ ball c r) →
        (Q.restrict H).real X ≤ Q.real H * C)
    (e : ∀ t : I, MeasurableSet[available t] G)
    (v : ∀ᵐ z ∂Q.restrict G, ∃ c ∈ s, origin z ∈ ball c r) :
    (Q.restrict G).real X ≤ Q.real G * C := by
  classical
  have p : I := ⟨0,by norm_num [I]⟩
  induction s using Finset.induction_on generalizing G with
  | empty =>
    have a : Q.restrict G = 0 := by
      have w : ∀ᵐ _z ∂Q.restrict G, False := by simpa using v
      simpa using w
    simp [measureReal_def,a,Measure.restrict_eq_zero.mp a]
  | @insert c s _ ih =>
    let T := {z : Book | origin z ∈ ball c r}
    have g : ∀ t : I, MeasurableSet[available t] T :=
      Process.known_start measurableSet_ball
    have mt : MeasurableSet T := available.le p T (g p)
    have mg : MeasurableSet G := available.le p G (e p)
    have a := u (G ∩ T) (fun t => (e t).inter (g t)) c
      ((ae_restrict_mem (mg.inter mt)).mono fun _ h => h.2)
    have b : (Q.restrict (G \ T)).real X ≤ Q.real (G \ T) * C := by
      apply ih (fun t => (e t).diff (g t))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset v,
        ae_restrict_mem (mg.diff mt)] with z w hz
      obtain ⟨y,j,k⟩ := w
      rcases Finset.mem_insert.mp j with rfl|m
      · exact False.elim (hz.2 k)
      exact ⟨y,m,k⟩
    have h := add_le_add a b
    rwa [mass_split G T X mg mt,← add_mul,measureReal_inter_add_sdiff mt] at h

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
